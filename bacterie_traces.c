/* SPDX-License-Identifier: AGPL-3.0-or-later
 * Copyright (C) 2026 Guy Nielsen
 * Idées et direction : Guy Nielsen. Code écrit avec Claude (Anthropic). */
/* bacterie_traces.c : des bactéries muettes, dont chaque geste laisse une trace.
 *
 *   gcc -O2 -o bacterie_traces bacterie_traces.c -lm
 *   ./bacterie_traces                 (Ctrl+C pour arrêter, --aide pour les options)
 *
 * Les organismes vivent dans une machine virtuelle : ni fichiers, ni réseau, ni système.
 *
 * Il n'existe aucune instruction pour parler. Mais chaque instruction exécutée libère
 * une molécule de déchet dans l'air du nid, où elle se diffuse (il faut un temps d'action),
 * s'accumule, puis s'évapore :
 *   0 percevoir  1 réparer  2 copier  3 diviser  4 calculer  5 parier 0  6 parier 1  7 reste
 *
 * SENTIR est l'unique sens. Il perçoit le dehors (la carte privée, qui pèse 1) et y
 * ajoute l'écart entre deux molécules A et B dans l'air du nid. A et B sont deux gènes.
 * Au départ A = B dans chaque famille : l'écart est toujours nul, le nez est fermé aux autres.
 *
 * L'ancêtre regarde et parie deux fois, par simple réflexe. Seul, cela ne lui sert à rien.
 *
 * UNE DONNE : un bit caché ; chacun a une carte privée, juste à 60 % ; deux temps
 * d'action séparés par DORMIR ; seul le dernier pari de chacun compte.
 */
#include <math.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

enum { RIEN, INVERSER, RETENIR, RAPPELER, SENTIR, PARIER, REPARER, COPIER,
       DIVISER, CROISER, DORMIR, SI_VRAI, SI_REPU, SI_FRAIS, NOPS };
static const char *NOM[NOPS] = { "RIEN", "INVERSER", "RETENIR", "RAPPELER", "SENTIR",
  "PARIER", "REPARER", "COPIER", "DIVISER", "CROISER", "DORMIR", "SI_VRAI", "SI_REPU", "SI_FRAIS" };
static const int DECHET[NOPS] = { 7, 4, 4, 4, 0, 5, 1, 2, 3, 3, 7, 7, 7, 7 };
#define NM 8
#define LMAX 64
#define LMIN 8
#define TETE 4            /* octets 0..3 : seuil de réserve, seuil de chaleur, molécule A, molécule B */
#define LESION (-1)

typedef struct {
  int16_t a[LMAX], b[LMAX], fils[LMAX];
  int n, nf, cop, rep, ip, acc, mem, pari, carte, gen, vif, neuf;
  int flaire, avant, mot;       /* observation seulement */
  float e;
} Org;

static int L = 48, C = 4, bilan = 20000, dep = 160, chaleur_sim = 0, traces = 1, nezA = -1, nezB = -1;
static long couper = 0, donnes = 0, graine = 0;
static double gain = 100, mise = 118, justesse = 0.60, usure = 0.0005, mutation = 0.002,
              partage = 0.5, malheur = 0.002, dispersion = 0, reste = 0;

static uint64_t S = 88172645463325252ULL;
static inline uint64_t r64(void) { S ^= S << 13; S ^= S >> 7; S ^= S << 17; return S * 2685821657736338717ULL; }
static inline double rnd(void) { return (r64() >> 11) * (1.0 / 9007199254740992.0); }
static inline int ri(int n) { return (int)((r64() >> 33) % (uint64_t)n); }
static uint64_t ns(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec * 1000000000ULL + t.tv_nsec; }
static volatile sig_atomic_t stop = 0;
static void fin(int s) { (void)s; stop = 1; }

/* Le monde est une suite de NN nids de M places. */
static Org *P; static float (*air)[NM], (*frais)[NM];   /* air du nid ; déchets pas encore diffusés */
static int N, M, NN;
static long naissances, morts, tour, st_pari, st_juste, st_fl, st_flj, st_vie, st_viefl, st_mot, st_crois;
static long prem_nez = 0;

static inline int gene(const Org *x, int i) { int v = x->a[i] > x->b[i] ? x->a[i] : x->b[i]; return v < 0 ? 0 : v; }
static void naitre(int i, const int16_t *g, int n, float e, int gen) {
  Org *x = &P[i]; memset(x, 0, sizeof *x);
  memcpy(x->a, g, n * sizeof *g); memcpy(x->b, g, n * sizeof *g);
  x->n = n; x->e = e; x->gen = gen; x->vif = x->neuf = 1; x->pari = -1;
}

/* --- chaleur : capteur réel du processeur, sinon simulée --- */
static char capteur[128] = ""; static double T = 40, Tref = 40, ecart = 0;
static int lireT(double *t) { FILE *f = fopen(capteur, "r"); double v; if (!f) return 0; int ok = fscanf(f, "%lf", &v) == 1; fclose(f); if (ok) *t = v / 1000; return ok; }
static void chercher_capteur(void) {
  for (int i = 0; i < 16 && !chaleur_sim; i++) {
    char p[128], n[64] = ""; snprintf(p, sizeof p, "/sys/class/hwmon/hwmon%d/name", i);
    FILE *f = fopen(p, "r"); if (!f) continue; if (fscanf(f, "%63s", n) != 1) n[0] = 0; fclose(f);
    if (!strcmp(n, "coretemp") || !strcmp(n, "k10temp") || !strcmp(n, "k8temp") || !strcmp(n, "zenpower")) {
      snprintf(capteur, sizeof capteur, "/sys/class/hwmon/hwmon%d/temp1_input", i);
      if (lireT(&T)) { Tref = T; return; }
      capteur[0] = 0;
    }
  }
}

static void copier(Org *x) {
  if (x->cop >= x->n) return;
  int v = x->a[x->cop] != LESION ? x->a[x->cop] : x->b[x->cop]; double r = rnd();
  if (v == LESION || r < mutation) v = ri(256);
  else if (r < mutation * 1.25) { x->cop++; return; }
  else if (r < mutation * 1.5 && x->nf < LMAX) x->fils[x->nf++] = v;
  if (x->nf < LMAX) x->fils[x->nf++] = v;
  x->cop++;
}
static void reparer(Org *x) {
  int i = x->rep % x->n, a = x->a[i], b = x->b[i];
  if (a == LESION && b == LESION) x->a[i] = x->b[i] = ri(256);
  else if (a == LESION) x->a[i] = b;
  else if (b == LESION) x->b[i] = a;
  x->rep = i + 1;
}
static void diviser(int i) {
  Org *x = &P[i]; int j = -1;
  if (x->cop < x->n) return;
  if (x->nf < LMIN) { x->nf = x->cop = 0; return; }
  if (rnd() < dispersion) { int k = ri(N); if (!P[k].vif) j = k; }
  else {
    int q = i / M * M, d0 = ri(M);
    for (int d = 0; d < M && j < 0; d++) if (!P[q + (d0 + d) % M].vif) j = q + (d0 + d) % M;
    for (int t = 0; t < 4 && j < 0; t++) {             /* nid plein : fonder un nid vide */
      int k = ri(NN) * M, vide = 1; for (int d = 0; d < M; d++) vide &= !P[k + d].vif;
      if (vide) j = k + ri(M);
    }
  }
  if (j < 0) return;
  x->e /= 2; naitre(j, x->fils, x->nf, x->e, x->gen + 1); x->nf = x->cop = 0; naissances++;
}

static int vivre(int i, int quota, int bit) {
  Org *x = &P[i]; float *o = air[i / M]; int fait = 0;
  while (fait < quota && x->e > 0 && x->ip < x->n) {
    int v = x->a[x->ip++]; fait++; x->e -= 1;
    if (v == LESION) continue;
    int op = v % NOPS;
    if (traces) frais[i / M][DECHET[op] + (op == PARIER && x->acc)] += 1;      /* exister suffit */
    switch (op) {
      case INVERSER: x->acc ^= 1; break;
      case RETENIR: x->mem = x->acc; break;
      case RAPPELER: x->acc = x->mem; break;
      case SENTIR: {                                       /* le dehors et les autres, un seul nez */
        float d = o[gene(x, 2) % NM] - o[gene(x, 3) % NM], t = d + (x->carte ? 1 : -1);
        x->acc = t != 0 ? t > 0 : x->carte;
        if (d != 0) { st_fl++; st_flj += x->acc == bit; x->flaire = 1; }
        break; }
      case PARIER: if (x->flaire && x->avant) x->mot = 1; if (!x->flaire) x->avant = 1; x->pari = x->acc; break;
      case REPARER: reparer(x); break;
      case COPIER: x->e -= 2; copier(x); break;
      case DIVISER: diviser(i); break;
      case CROISER: {
        x->e -= 2; Org *y = &P[i / M * M + ri(M)];
        if (y->vif && y != x && x->cop < x->n) {
          for (int k = 0; k < 4 && x->cop < x->n; k++, x->cop++)
            if (x->cop < y->n && x->nf < LMAX) { int g = y->a[x->cop]; x->fils[x->nf++] = g == LESION ? ri(256) : g; }
          st_crois++;
        } break; }
      case DORMIR: return fait;
      case SI_VRAI: if (!x->acc) x->ip++; break;
      case SI_REPU: if (x->e < gene(x, 0) * 8) x->ip++; break;
      case SI_FRAIS: if (ecart > gene(x, 1) / 8.0) x->ip++; break;
    }
  }
  return fait;
}

static int pop(void) { int k = 0; for (int i = 0; i < N; i++) k += P[i].vif; return k; }

static void donne(void) {
  tour++;
  if (couper && tour == couper) traces = 0;
  int bit = (int)(r64() >> 63), quota = (int)(40 / (1 + ecart / 20)); if (quota < 6) quota = 6;
  double p = usure * pow(2, fmin(ecart / 10, 5)); long calc = 0;
  for (int q = 0; q < NN; q++) for (int c = 0; c < NM; c++) air[q][c] *= reste;
  for (int i = 0; i < N; i++) if (P[i].vif) {
    Org *x = &P[i]; x->neuf = 0; x->ip = TETE; x->pari = -1; x->flaire = x->avant = x->mot = 0;
    x->carte = rnd() < justesse ? bit : !bit;
    if (rnd() < p * 2 * x->n) (rnd() < .5 ? x->a : x->b)[ri(x->n)] = LESION;
  }
  for (int t = 0; t < 2; t++) {
   for (int q = 0; q < NN; q++) {
    int o = ri(M), s = 1 + 2 * ri(M);                     /* ordre changeant dans le nid */
    if (M % 2) s = 1;
    for (int d = 0; d < M; d++) { int i = q * M + (o + d * s) % M; if (P[i].vif && !P[i].neuf) calc += vivre(i, quota, bit); }
   }
   for (int q = 0; q < NN; q++) for (int c = 0; c < NM; c++) air[q][c] += frais[q][c], frais[q][c] = 0;   /* diffusion */
  }
  for (int q = 0; q < NN; q++) {
    int fleau = rnd() < malheur, k = 0; double tot = 0;
    for (int i = q * M; i < q * M + M; i++) if (P[i].vif) {
      Org *x = &P[i]; st_vie++; st_viefl += x->flaire; st_mot += x->mot;
      if (x->pari >= 0) { st_pari++; if (x->pari == bit) { x->e = fmin(4000, x->e + gain); st_juste++; } else x->e -= mise; }
      if (fleau) x->e = 0;
      k++; tot += x->e;
    }
    for (int i = q * M; i < q * M + M; i++) if (P[i].vif) {
      if (!fleau) P[i].e += partage * (tot / k - P[i].e);
      if (P[i].e <= 0) { P[i].vif = 0; morts++; }
    }
    if (fleau) memset(air[q], 0, sizeof air[q]);
  }
  if (capteur[0]) { if (tour % 100 == 0) lireT(&T); }
  else T += calc * 0.0276 / N - (T - Tref) * 0.02;
  ecart = fmax(0, T - Tref);
  if (!graine && tour % 100 == 0) { S ^= ns(); if (!S) S = 1; }
}

static void afficher(void) {
  int k = pop(), gm = 0; double lon = 0; long nez[NM][NM] = {{0}};
  for (int i = 0; i < N; i++) if (P[i].vif) { if (P[i].gen > gm) gm = P[i].gen; lon += P[i].n; nez[gene(&P[i], 2) % NM][gene(&P[i], 3) % NM]++; }
  int A = 0, B = 0; for (int a = 0; a < NM; a++) for (int b = 0; b < NM; b++) if (nez[a][b] > nez[A][B]) A = a, B = b;
  double fl = st_vie ? 100. * st_viefl / st_vie : 0;
  if (!prem_nez && fl > 50) prem_nez = tour;
  printf("donne %8ld | vivants %4d | gen %6d | justes %4.1f%% | sentent les autres %3.0f%% | alors justes %4.1f%% | nez %d>%d (%.0f%%) | paris-messages %3.0f%% | long. %.0f | +%.0f°C\n",
         tour, k, gm, st_pari ? 100. * st_juste / st_pari : 0, fl, st_fl ? 100. * st_flj / st_fl : 0,
         A, B, k ? 100. * nez[A][B] / k : 0, st_vie ? 100. * st_mot / st_vie : 0, k ? lon / k : 0, ecart);
  fflush(stdout); st_pari = st_juste = st_fl = st_flj = st_vie = st_viefl = st_mot = st_crois = 0;
}
static int memes(const Org *x, const Org *y) { if (x->n != y->n) return 0; for (int i = TETE; i < x->n; i++) if (gene(x, i) % NOPS != gene(y, i) % NOPS) return 0; return 1; }
static void genomes(void) {
  char *vu = calloc(N, 1); int *ch = calloc(N, sizeof(int)); if (!vu || !ch) return;
  for (int i = 0; i < N; i++) if (P[i].vif && !vu[i]) { ch[i] = 1; for (int j = i + 1; j < N; j++) if (P[j].vif && !vu[j] && memes(&P[i], &P[j])) { vu[j] = 1; ch[i]++; } }
  puts("Genomes les plus repandus :");
  for (int r = 0; r < 3; r++) {
    int m = 0; for (int i = 0; i < N; i++) if (ch[i] > ch[m]) m = i;
    if (!ch[m]) break;
    printf("  x%d [nez %d>%d] :", ch[m], gene(&P[m], 2) % NM, gene(&P[m], 3) % NM);
    for (int i = TETE; i < P[m].n; i++) printf(" %s", NOM[gene(&P[m], i) % NOPS]);
    puts(""); ch[m] = 0;
  }
  free(vu); free(ch);
}
static void aide(void) {
  puts("Options (valeur par defaut) :\n"
       "  --donnes N       0 = sans fin (0)\n  --bilan N        (20000)\n  --cote N         N x N places (48)\n"
       "  --nid C          C x C places par nid (4)\n  --sans-trace     les gestes ne laissent rien (temoin)\n  --couper N       les traces disparaissent a la donne N (temoin)\n"
       "  --nez A,B        nez de depart de tous, par ex. 6,5 (sinon ferme)\n"
       "  --dispersion X   0 = enfants dans le nid, 1 = n'importe ou (0)\n  --reste X        part des traces qui survit d'une donne a l'autre (0)\n"
       "  --justesse X (0.60)   --gain X (100)   --mise X (118)   --partage X (0.5)\n"
       "  --malheur X (0.002)   --usure X (0.0005)   --mutation X (0.002)\n  --graine N   --chaleur-simulee");
  exit(0);
}
int main(int c, char **v) {
  struct { const char *n; double *d; } od[] = { {"--dispersion", &dispersion}, {"--reste", &reste}, {"--justesse", &justesse}, {"--gain", &gain},
    {"--mise", &mise}, {"--partage", &partage}, {"--malheur", &malheur}, {"--usure", &usure}, {"--mutation", &mutation} };
  for (int i = 1; i < c; i++) {
    char *o = v[i]; int ok = 0;
    if (!strcmp(o, "--sans-trace")) { traces = 0; continue; }
    if (!strcmp(o, "--chaleur-simulee")) { chaleur_sim = 1; continue; }
    if (i + 1 >= c) aide();
    char *w = v[++i];
    for (size_t k = 0; k < sizeof od / sizeof *od; k++) if (!strcmp(o, od[k].n)) { *od[k].d = atof(w); ok = 1; }
    if (!strcmp(o, "--donnes")) donnes = atol(w), ok = 1;
    if (!strcmp(o, "--bilan")) bilan = atoi(w), ok = 1;
    if (!strcmp(o, "--cote")) L = atoi(w), ok = 1;
    if (!strcmp(o, "--nid")) C = atoi(w), ok = 1;
    if (!strcmp(o, "--nez")) ok = sscanf(w, "%d,%d", &nezA, &nezB) == 2 && nezA >= 0 && nezB >= 0 && nezA < NM && nezB < NM;
    if (!strcmp(o, "--couper")) couper = atol(w), ok = 1;
    if (!strcmp(o, "--graine")) graine = atol(w), ok = 1;
    if (!ok) aide();
  }
  if (C < 1 || L < 13 || L > 1000 || L % C || bilan < 1) { fprintf(stderr, "--cote (13 a 1000) doit etre un multiple de --nid\n"); return 1; }
  S ^= graine ? (uint64_t)graine * 0x9E3779B97F4A7C15ULL : ns();
  if (!S) S = 1;
  for (int i = 0; i < 20; i++) r64();
  N = L * L; M = C * C; NN = N / M; P = calloc(N, sizeof(Org)); air = calloc(NN, sizeof *air); frais = calloc(NN, sizeof *frais); if (!P || !air || !frais) return 1;
  chercher_capteur(); signal(SIGINT, fin); signal(SIGTERM, fin);
  printf("chaleur : %s\n", capteur[0] ? capteur : "simulee");
  int16_t anc[] = { 60, 60, 0, 0, SENTIR, PARIER, DORMIR, SENTIR, PARIER, REPARER, REPARER, SI_REPU, COPIER, SI_REPU, COPIER, DIVISER, DORMIR };
  for (int k = 0; k < dep; k++) { int i; do i = ri(N); while (P[i].vif); anc[2] = anc[3] = k % NM; if (nezA >= 0) anc[2] = nezA, anc[3] = nezB; naitre(i, anc, sizeof anc / sizeof *anc, 1500, 0); }
  while (!stop && (!donnes || tour < donnes)) { donne(); if (tour % bilan == 0) { afficher(); if (!pop()) break; } }
  if (!pop()) { printf("EXTINCTION avant la donne %ld.\n", tour); return 0; }
  if (st_pari) afficher();
  printf("Naissances %ld, morts %ld.", naissances, morts);
  if (prem_nez) printf(" La majorite sent les autres depuis la donne %ld environ.", prem_nez);
  puts(""); genomes(); return 0;
}
