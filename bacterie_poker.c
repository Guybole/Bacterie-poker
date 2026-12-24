/* SPDX-License-Identifier: AGPL-3.0-or-later
 * Copyright (C) 2026 Guy Nielsen
 * Idées et direction : Guy Nielsen. Code écrit avec Claude (Anthropic). */
/* bacterie_poker.c : des bactéries informatiques qui jouent au poker.
 *
 *   gcc -O2 -o bacterie_poker bacterie_poker.c -lm
 *   ./bacterie_poker                  (Ctrl+C pour arrêter, --aide pour les options)
 *
 * Les organismes vivent dans une machine virtuelle : ni fichiers, ni réseau, ni système.
 *
 * UNE DONNE
 *   1. Le dehors tire un bit caché. Chacun reçoit une carte privée, juste à 60 %.
 *   2. Premier temps : on regarde sa carte, on parle si on veut (cela coûte).
 *   3. Second temps : on écoute ses voisins, on parie.
 *   4. Les gagnants d'un même voisinage se partagent le pot. Les perdants paient.
 *   Informer un voisin l'aide donc à gagner, mais réduit sa propre part.
 *
 * Un mot est un simple bit, sans sens imposé, qui s'évapore en deux temps.
 * LE NID (--nid C, cases de C x C ; --nid 0 pour s'en passer)
 *   On n'écoute que son nid. Une part de l'énergie y est mise en commun, comme la
 *   nourriture échangée de bouche à bouche. Dans un nid, le pot n'est pas disputé.
 *   Nid plein : les enfants partent fonder seules un nid vide. Un nid entier peut
 *   disparaître d'un coup (la pluie, un tamanoir) et laisser la place à d'autres.
 *
 * L'odeur de famille est un gène : elle s'hérite, mute, et peut donc être imitée.
 */
#include <math.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <unistd.h>

enum { RIEN, CARTE, INVERSER, RETENIR, RAPPELER, DIRE, ECOUTER, PESER, TRANCHER, PARIER,
       REPARER, COPIER, DIVISER, CROISER, DORMIR, SI_ENTENDU, SI_FAMILLE, SI_REPU,
       SI_FRAIS, SI_VRAI, NOPS };
static const char *NOM[NOPS] = { "RIEN", "CARTE", "INVERSER", "RETENIR", "RAPPELER", "DIRE",
  "ECOUTER", "PESER", "TRANCHER", "PARIER", "REPARER", "COPIER", "DIVISER", "CROISER", "DORMIR",
  "SI_ENTENDU", "SI_FAMILLE", "SI_REPU", "SI_FRAIS", "SI_VRAI" };

#define LMAX 64
#define LMIN 7
#define TETE 3            /* octets 0..2 : seuil de réserve, seuil de chaleur, odeur */
#define LESION (-1)
#define NS 4

typedef struct {
  int16_t a[LMAX], b[LMAX], fils[LMAX];
  int n, nf, cop, rep, ip, acc, mem, tot, entendu, famille, vois, dir, pari, carte, gen, souche;
  int vif, neuf, parle;
  float e;
} Org;

/* --- options --- */
static int L = 48, C = 4, bilan = 5000, dep = 40, seule = -1, reparation = 1, chaleur_sim = 0, croisement = 1;
static long donnes = 0, graine = 0;
static double soleil = 600, gain_max = 200, mise = 280, justesse = 0.60, usure = 0.0005,
              mutation = 0.002, cout_mot = 1, partage = 0.5, malheur = 0.002, dispersion = 0.0, pause_s = 0;
static const char *source = "donne", *fichier = NULL;

/* --- hasard --- */
static uint64_t S = 88172645463325252ULL;
static inline uint64_t r64(void) { S ^= S << 13; S ^= S >> 7; S ^= S << 17; return S * 2685821657736338717ULL; }
static inline double rnd(void) { return (r64() >> 11) * (1.0 / 9007199254740992.0); }
static inline int ri(int n) { return (int)((r64() >> 33) % (uint64_t)n); }
static uint64_t ns(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec * 1000000000ULL + t.tv_nsec; }

static volatile sig_atomic_t stop = 0;
static void fin(int s) { (void)s; stop = 1; }

static Org *P; static int N;
static int8_t *mot, *mot2, *age_mot;     /* mot lisible, mot en attente, temps restant */
static const int DX[8] = { 1, 1, 0, -1, -1, -1, 0, 1 }, DY[8] = { 0, 1, 1, 1, 0, -1, -1, -1 };
static inline int voisin(int i, int d) {
  int x = (i % L + DX[d] + L) % L, y = (i / L + DY[d] + L) % L; return y * L + x;
}

static inline int dans_nid(int i, int k) {   /* k-ieme case du nid de i */
  int x = i % L / C * C + k % C, y = i / L / C * C + k / C; return y * L + x;
}

static const char *NS_NOM[NS] = { "solitaire", "franche", "menteuse", "mefiante" };
#define FIN_VIE REPARER, REPARER, SI_REPU, COPIER, SI_REPU, COPIER, DIVISER, DORMIR
#define ECO ECOUTER, PESER
#define ECF ECOUTER, SI_FAMILLE, PESER
static const int16_t ANC[NS][48] = {
  { 60, 60,  20, CARTE, PARIER, DORMIR, FIN_VIE, -9 },
  { 60, 60,  90, CARTE, DIRE, PESER, DORMIR, ECO, ECO, ECO, ECO, TRANCHER, PARIER, FIN_VIE, -9 },
  { 60, 60, 160, CARTE, PESER, INVERSER, DIRE, DORMIR, ECO, ECO, ECO, ECO, TRANCHER, PARIER, FIN_VIE, -9 },
  { 60, 60, 230, CARTE, DIRE, PESER, DORMIR, ECF, ECF, ECF, ECF, TRANCHER, PARIER, FIN_VIE, -9 },
};

static void naitre(int i, const int16_t *g, int n, float e, int gen, int souche) {
  Org *x = &P[i]; memset(x, 0, sizeof *x);
  memcpy(x->a, g, n * sizeof *g); memcpy(x->b, g, n * sizeof *g);
  x->n = n; x->e = e; x->gen = gen; x->souche = souche; x->vif = 1; x->neuf = 1; x->pari = -1; x->vois = -1;
  x->dir = ri(C ? C * C : 8);
}

/* --- le dehors --- */
static double passe[101]; static int npasse;
static int cmpd(const void *a, const void *b) { double x = *(double *)a, y = *(double *)b; return (x > y) - (x < y); }
static int dehors(void) {
  double v;
  if (!strcmp(source, "donne")) return (int)(r64() >> 63);
  if (!strcmp(source, "duree")) {
    volatile unsigned s = 0; uint64_t t = ns(); for (int i = 0; i < 3000; i++) s += i; v = (double)(ns() - t);
  } else {
    FILE *f = fopen(fichier, "r"); if (!f || fscanf(f, "%lf", &v) != 1) { fprintf(stderr, "capteur illisible : %s\n", fichier); exit(1); } fclose(f);
  }
  passe[npasse++ % 101] = v;
  int k = npasse < 101 ? npasse : 101; double t[101]; memcpy(t, passe, k * sizeof *t);
  qsort(t, k, sizeof *t, cmpd); return v > t[k / 2];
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
      if (lireT(&T)) { Tref = T; return; } capteur[0] = 0;
    }
  }
}

/* --- statistiques --- */
static long st_pari, st_juste, st_mot, st_vrai, st_ecoute, st_fam, st_crois, naissances, morts, tour;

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
  else if (a == LESION) x->a[i] = b; else if (b == LESION) x->b[i] = a;
  x->rep = i + 1;
}
static inline int gene(Org *x, int i) { int v = x->a[i] > x->b[i] ? x->a[i] : x->b[i]; return v < 0 ? 0 : v; }

static void diviser(int i) {
  Org *x = &P[i];
  if (x->cop < x->n) return;
  if (x->nf < LMIN) { x->nf = x->cop = 0; return; }
  int j = -1;
  if (rnd() < dispersion) { int k = ri(N); if (!P[k].vif) j = k; }
  else if (C) {
    int m = C * C, d0 = ri(m);
    for (int d = 0; d < m; d++) { int k = dans_nid(i, (d0 + d) % m); if (!P[k].vif) { j = k; break; } }
    if (j < 0) for (int essai = 0; essai < 4 && j < 0; essai++) {   /* essaimage */
      int k = ri(N), vide = 1; for (int d = 0; d < m; d++) vide &= !P[dans_nid(k, d)].vif;
      if (vide) j = k;
    }
  } else { int d0 = ri(8); for (int d = 0; d < 8; d++) { int k = voisin(i, (d0 + d) % 8); if (!P[k].vif) { j = k; break; } } }
  if (j < 0) return;                                   /* pas de place : on attend */
  x->e /= 2; naitre(j, x->fils, x->nf, x->e, x->gen + 1, x->souche);
  x->nf = x->cop = 0; naissances++;
}

/* Exécute jusqu'à DORMIR, la fin du génome ou l'épuisement du temps de calcul. */
static int vivre(int i, int quota) {
  Org *x = &P[i]; int fait = 0;
  while (fait < quota && x->e > 0 && x->ip < x->n) {
    int v = x->a[x->ip++]; fait++; x->e -= 1;
    if (v == LESION) continue;
    switch (v % NOPS) {
      case CARTE: x->acc = x->carte; x->entendu = 1; break;
      case INVERSER: x->acc ^= 1; break;
      case RETENIR: x->mem = x->acc; break;
      case RAPPELER: x->acc = x->mem; break;
      case DIRE: x->e -= cout_mot; if (!x->parle) { st_mot++; st_vrai += x->acc == x->carte; } x->parle = 1; mot2[i] = x->acc; break;
      case ECOUTER: {
        x->entendu = x->famille = 0; x->vois = -1;
        int m = C ? C * C : 8;
        for (int k = 0; k < m; k++) {
          int j = C ? dans_nid(i, x->dir) : voisin(i, x->dir); x->dir = (x->dir + 1) % m;
          if (j != i && P[j].vif && mot[j] >= 0) {
            x->acc = mot[j]; x->entendu = 1; x->vois = j; x->famille = gene(&P[j], 2) == gene(x, 2);
            st_ecoute++; st_fam += x->famille; break;
          }
        } break; }
      case PESER: if (x->entendu) x->tot += x->acc ? 1 : -1; break;
      case TRANCHER: if (x->tot) x->acc = x->tot > 0; x->tot = 0; break;
      case PARIER: x->pari = x->acc; break;
      case REPARER: if (reparation) reparer(x); break;
      case COPIER: x->e -= 2; copier(x); break;
      case DIVISER: diviser(i); break;
      case CROISER: {                                   /* emprunte 4 gènes au dernier voisin écouté */
        x->e -= 2; int j = x->vois >= 0 ? x->vois : C ? dans_nid(i, ri(C * C)) : voisin(i, ri(8)); Org *y = &P[j];
        if (croisement && y->vif && x->cop < x->n) {
          for (int k = 0; k < 4 && x->cop < x->n; k++, x->cop++)
            if (x->cop < y->n && x->nf < LMAX) { int g = y->a[x->cop]; x->fils[x->nf++] = g == LESION ? ri(256) : g; }
          st_crois++;
        } break; }
      case DORMIR: return fait;
      case SI_ENTENDU: if (!x->entendu) x->ip++; break;
      case SI_FAMILLE: if (!x->famille) x->ip++; break;
      case SI_REPU: if (x->e < gene(x, 0) * 8) x->ip++; break;
      case SI_FRAIS: if (ecart > gene(x, 1) / 8.0) x->ip++; break;
      case SI_VRAI: if (!x->acc) x->ip++; break;
    }
  }
  return fait;
}

static int pop(void) { int k = 0; for (int i = 0; i < N; i++) k += P[i].vif; return k; }

static void donne(void) {
  tour++;
  int bit = dehors(), quota = (int)(40 / (1 + ecart / 20)); if (quota < 6) quota = 6;
  double p = usure * pow(2, fmin(ecart / 10, 5)); long calc = 0;
  for (int i = 0; i < N; i++) if (P[i].vif) {
    Org *x = &P[i]; x->neuf = 0; x->ip = TETE; x->pari = -1; x->parle = 0; x->tot = 0; x->entendu = x->famille = 0; x->vois = -1;
    x->carte = rnd() < justesse ? bit : !bit;
    if (rnd() < p * 2 * x->n) (rnd() < .5 ? x->a : x->b)[ri(x->n)] = LESION;
  }
  for (int temps = 0; temps < 2; temps++) {
    memset(mot2, -1, N); int o = ri(N);
    for (int k = 0; k < N; k++) { int i = (k + o) % N; if (P[i].vif && !P[i].neuf) calc += vivre(i, quota); }
    for (int i = 0; i < N; i++) {
      if (mot2[i] >= 0) { mot[i] = mot2[i]; age_mot[i] = 2; }
      else if (age_mot[i] && --age_mot[i] == 0) mot[i] = -1;
    }
  }
  for (int i = 0; i < N; i++) if (P[i].vif && P[i].pari >= 0) {
    Org *x = &P[i]; st_pari++;
    if (x->pari == bit) {
      int g = 1; if (!C) for (int d = 0; d < 8; d++) { Org *y = &P[voisin(i, d)]; g += y->vif && y->pari == bit; }
      x->e += C ? gain_max : fmin(gain_max, soleil / g); if (x->e > 4000) x->e = 4000; st_juste++;
    } else x->e -= mise;
  }
  if (C) for (int y = 0; y < L; y += C) for (int x = 0; x < L; x += C) {
    int i = y * L + x, m = C * C, k = 0; double tot = 0;
    int fleau = rnd() < malheur;
    for (int d = 0; d < m; d++) { Org *o = &P[dans_nid(i, d)]; if (o->vif) { k++; tot += o->e; if (fleau) o->e = 0; } }
    if (k && !fleau) for (int d = 0; d < m; d++) { Org *o = &P[dans_nid(i, d)]; if (o->vif) o->e += partage * (tot / k - o->e); }
  }
  for (int i = 0; i < N; i++) if (P[i].vif && P[i].e <= 0) { P[i].vif = 0; mot[i] = -1; age_mot[i] = 0; morts++; }
  if (capteur[0]) { if (tour % 100 == 0) lireT(&T); } else T += calc * 0.0002 * 2304 / N * 0.06 - (T - Tref) * 0.02;
  ecart = fmax(0, T - Tref);
  if (!graine && tour % 100 == 0) { S ^= ns(); if (!S) S = 1; }   /* le bruit de la machine nourrit le hasard */
}

static void afficher(void) {
  int k = pop(), s[NS] = { 0 }, parl = 0, gm = 0, od[256] = { 0 }, nod = 0; double lon = 0;
  for (int i = 0; i < N; i++) if (P[i].vif) { s[P[i].souche]++; parl += P[i].parle; if (P[i].gen > gm) gm = P[i].gen; od[gene(&P[i], 2)]++; lon += P[i].n; }
  for (int i = 0; i < 256; i++) nod += od[i] > k / 100;
  printf("donne %8ld | vivants %4d | gen %5d | justes %4.1f%% | parlent %3d%% | francs %3.0f%% | ecoute en famille %3.0f%% | odeurs %2d | croisements %ld | long. %.0f | +%.0f°C |",
         tour, k, gm, st_pari ? 100. * st_juste / st_pari : 0, k ? 100 * parl / k : 0, st_mot ? 100. * st_vrai / st_mot : 0,
         st_ecoute ? 100. * st_fam / st_ecoute : 0, nod, st_crois, k ? lon / k : 0, ecart);
  for (int i = 0; i < NS; i++) printf(" %s %d", NS_NOM[i], s[i]);
  puts(""); fflush(stdout);
  st_pari = st_juste = st_mot = st_vrai = st_ecoute = st_fam = st_crois = 0;
}

static int memes(Org *x, Org *y) { if (x->n != y->n) return 0; for (int i = TETE; i < x->n; i++) if (gene(x, i) % NOPS != gene(y, i) % NOPS) return 0; return 1; }
static void genomes(void) {
  char *vu = calloc(N, 1); int *ch = calloc(N, sizeof(int));
  for (int i = 0; i < N; i++) if (P[i].vif && !vu[i]) { ch[i] = 1; for (int j = i + 1; j < N; j++) if (P[j].vif && !vu[j] && memes(&P[i], &P[j])) { vu[j] = 1; ch[i]++; } }
  puts("Genomes les plus repandus :");
  for (int r = 0; r < 4; r++) {
    int m = 0; for (int i = 0; i < N; i++) if (ch[i] > ch[m]) m = i;
    if (!ch[m]) break;
    printf("  x%d [%s, odeur %d] :", ch[m], NS_NOM[P[m].souche], gene(&P[m], 2));
    for (int i = TETE; i < P[m].n; i++) printf(" %s", NOM[gene(&P[m], i) % NOPS]);
    puts(""); ch[m] = 0;
  }
  free(vu); free(ch);
}

static void aide(void) {
  puts("Options (valeur par defaut) :\n"
       "  --source donne|duree|fichier  origine du bit cache (donne)\n  --fichier F      capteur a lire\n"
       "  --donnes N       0 = sans fin (0)\n  --bilan N        (5000)\n  --cote N         cote de la grille (48)\n"
       "  --souche S       une seule famille : solitaire, franche, menteuse, mefiante\n"
       "  --mot X          cout d'un mot (1)\n  --dispersion X   0 = enfants a cote, 1 = n'importe ou (0)\n"
       "  --justesse X     fiabilite d'une carte (0.60)\n  --soleil X       pot par voisinage, sans nid seulement (600)\n"
       "  --nid C          cote d'un nid, 0 = sans nid (4)\n  --partage X      energie mise en commun, 0 a 1 (0.5)\n"
       "  --malheur X      risque qu'un nid entier disparaisse, par donne (0.002)\n"
       "  --gain X         gain maximal d'un pari (200)\n  --mise X         perte d'un pari faux (280)\n"
       "  --usure X (0.0005)   --mutation X (0.002)   --pause S (0)   --graine N\n"
       "  --sans-croisement   --sans-reparation   --chaleur-simulee");
  exit(0);
}

int main(int c, char **v) {
  for (int i = 1; i < c; i++) {
    char *o = v[i];
    if (!strcmp(o, "--aide") || !strcmp(o, "--help")) aide();
    if (!strcmp(o, "--sans-croisement")) { croisement = 0; continue; }
    if (!strcmp(o, "--sans-reparation")) { reparation = 0; continue; }
    if (!strcmp(o, "--chaleur-simulee")) { chaleur_sim = 1; continue; }
    if (i + 1 >= c) aide();
    char *w = v[++i];
    if (!strcmp(o, "--source")) source = w; else if (!strcmp(o, "--fichier")) { fichier = w; source = "fichier"; }
    else if (!strcmp(o, "--donnes")) donnes = atol(w); else if (!strcmp(o, "--bilan")) bilan = atoi(w);
    else if (!strcmp(o, "--cote")) L = atoi(w); else if (!strcmp(o, "--mot")) cout_mot = atof(w);
    else if (!strcmp(o, "--dispersion")) dispersion = atof(w); else if (!strcmp(o, "--justesse")) justesse = atof(w);
    else if (!strcmp(o, "--soleil")) soleil = atof(w); else if (!strcmp(o, "--usure")) usure = atof(w);
    else if (!strcmp(o, "--mutation")) mutation = atof(w); else if (!strcmp(o, "--pause")) pause_s = atof(w);
    else if (!strcmp(o, "--nid")) C = atoi(w); else if (!strcmp(o, "--partage")) partage = atof(w);
    else if (!strcmp(o, "--malheur")) malheur = atof(w);
    else if (!strcmp(o, "--gain")) gain_max = atof(w); else if (!strcmp(o, "--mise")) mise = atof(w);
    else if (!strcmp(o, "--graine")) graine = atol(w);
    else if (!strcmp(o, "--souche")) { for (int k = 0; k < NS; k++) if (!strcmp(w, NS_NOM[k])) seule = k; if (seule < 0) aide(); }
    else aide();
  }
  if (C < 0 || (C && L % C)) { fprintf(stderr, "--cote doit etre un multiple de --nid\n"); return 1; }
  if (L < 8 || L > 1000 || bilan < 1 || (strcmp(source, "donne") && strcmp(source, "duree") && !fichier)) aide();
  S ^= graine ? (uint64_t)graine * 0x9E3779B97F4A7C15ULL : ns(); if (!S) S = 1;
  for (int i = 0; i < 20; i++) r64();
  N = L * L; P = calloc(N, sizeof(Org)); mot = malloc(N); mot2 = malloc(N); age_mot = calloc(N, 1);
  if (!P || !mot || !mot2 || !age_mot) return 1;
  memset(mot, -1, N); chercher_capteur(); signal(SIGINT, fin); signal(SIGTERM, fin);
  printf("chaleur : %s\n", capteur[0] ? capteur : "simulee");
  for (int s = 0; s < NS; s++) if (seule < 0 || s == seule) {
    int n = 0; while (ANC[s][n] != -9) n++;
    for (int k = 0; k < dep; k++) { int i; do i = ri(N); while (P[i].vif); naitre(i, ANC[s], n, 1500, 0, s); }
  }
  while (!stop && (!donnes || tour < donnes)) {
    donne();
    if (tour % bilan == 0) { afficher(); if (!pop()) break; }
    if (pause_s > 0) usleep((useconds_t)(pause_s * 1e6));
  }
  if (!pop()) { printf("EXTINCTION avant la donne %ld. Naissances %ld, morts %ld.\n", tour, naissances, morts); return 0; }
  if (st_pari) afficher();
  printf("Naissances %ld, morts %ld.\n", naissances, morts); genomes();
  return 0;
}
