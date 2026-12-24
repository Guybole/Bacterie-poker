#!/usr/bin/env python3
# SPDX-License-Identifier: AGPL-3.0-or-later
# Copyright (C) 2026 Guy Nielsen
# Idées et direction : Guy Nielsen. Code écrit avec Claude (Anthropic).
"""
bacterie.py : une "bactérie informatique" minimale. Python 3.8+, aucune dépendance.

Les organismes vivent dans une machine virtuelle : ils n'ont accès ni aux
fichiers, ni au réseau, ni au système. Ctrl+C arrête tout.

LOIS PHYSIQUES (fixes, identiques pour tous, hors de portée des organismes)
  énergie : chaque instruction coûte. À zéro, l'organisme meurt.
  usure   : chaque octet du génome peut se léser, y compris le code qui répare.
  chaleur : plus il fait chaud, plus l'usure est rapide et le temps de calcul court.
  place   : le nombre d'organismes est limité.
  soleil  : une quantité fixe d'énergie par tour, partagée entre ceux qui
            prédisent correctement le prochain état d'un signal extérieur.

EXEMPLES
  python3 bacterie.py                        signal = durée réelle d'un calcul
  python3 bacterie.py --source jour          signal artificiel, pour débuter
  python3 bacterie.py --source bruit         hasard pur : doit mourir de faim
  python3 bacterie.py --source fichier --fichier /sys/class/hwmon/hwmon0/temp1_input --pause 0.5
"""
import argparse, glob, math, random, sys, time
from collections import Counter, deque

NOMS = ["RIEN", "SENTIR", "INVERSER", "RETENIR", "RAPPELER", "COMPARER", "PARIER",
        "REPARER", "COPIER", "DIVISER", "DORMIR", "SI_VRAI", "SI_REPU", "SI_FRAIS",
        "RIEN", "RIEN"]
(RIEN, SENTIR, INVERSER, RETENIR, RAPPELER, COMPARER, PARIER, REPARER, COPIER,
 DIVISER, DORMIR, SI_VRAI, SI_REPU, SI_FRAIS) = range(14)
LESION = -1
LMIN, LMAX = 6, 64

# Deux premiers octets : seuils hérités (réserve, chaleur). Le reste est exécuté en boucle.
ANCETRE = [60, 60, SENTIR, PARIER, REPARER, REPARER,
           SI_REPU, COPIER, SI_REPU, COPIER, DIVISER, DORMIR]


class Organisme:
    __slots__ = ("a", "b", "ip", "e", "acc", "mem", "pari", "rep", "cop",
                 "fils", "age", "gen", "justes", "paris")

    def __init__(self, genome, energie, gen=0):
        self.a, self.b = list(genome), list(genome)   # deux brins, comme l'ADN
        self.ip, self.e = 2, energie
        self.acc = self.mem = 0
        self.pari = None
        self.rep = self.cop = 0
        self.fils = []
        self.age, self.gen = 0, gen
        self.justes = self.paris = 0


class Signal:
    """Le dehors. Donne un bit par tour : au-dessus ou non de sa médiane récente."""

    def __init__(self, source, fichier=None):
        self.source, self.fichier = source, fichier
        self.passe = deque(maxlen=101)
        self.t = 0
        self.brut = 0.0

    def lire(self):
        self.t += 1
        s = self.source
        if s == "duree":
            d = time.perf_counter_ns(); sum(range(300))
            v = time.perf_counter_ns() - d
        elif s == "fichier":
            with open(self.fichier) as f:
                v = float(f.read().split()[0])
        elif s == "jour":
            v = math.sin(self.t * 2 * math.pi / 24) + random.gauss(0, 0.25)
        else:
            v = random.random()
        self.brut = v
        self.passe.append(v)
        return int(v > sorted(self.passe)[len(self.passe) // 2])


class Chaleur:
    """Température réelle du processeur si un capteur existe, sinon simulée."""

    def __init__(self, simulee=False):
        self.capteur = None
        if not simulee:
            for nom in glob.glob("/sys/class/hwmon/hwmon*/name"):
                try:
                    if open(nom).read().strip() in ("coretemp", "k10temp", "k8temp", "zenpower"):
                        c = nom[:-4] + "temp1_input"
                        float(open(c).read()); self.capteur = c; break
                except (OSError, ValueError):
                    pass
        self.ref = self.lire_capteur() if self.capteur else 40.0
        self.t = self.ref

    def lire_capteur(self):
        return float(open(self.capteur).read()) / 1000

    def maj(self, tour, calculs):
        if self.capteur:
            if tour % 50 == 0:
                try: self.t = self.lire_capteur()
                except (OSError, ValueError): pass
        else:   # chaque calcul chauffe, l'écart avec l'air se dissipe
            self.t += calculs * 0.0002 - (self.t - self.ref) * 0.02
        return max(0.0, self.t - self.ref)


class Monde:
    def __init__(self, o):
        self.o = o
        self.signal = Signal(o.source, o.fichier)
        self.chaleur = Chaleur(o.chaleur_simulee)
        self.pop = [Organisme(ANCETRE, 800) for _ in range(o.depart)]
        self.tour = self.calculs = self.naissances = self.morts = 0
        self.ecart = 0.0
        self.bit = self.signal.lire()
        self.fenetre = [0, 0]

    def semer_hasard(self):
        # Les bits faibles de la durée des calculs alimentent le hasard (mutations, usure).
        if self.o.graine is None:
            random.seed(random.getrandbits(64) ^ time.perf_counter_ns())

    def user(self, x, p):
        n = len(x.a)
        if random.random() < p * 2 * n:
            brin = x.a if random.random() < .5 else x.b
            brin[random.randrange(n)] = LESION

    def reparer(self, x):
        i = x.rep % len(x.a)
        a, b = x.a[i], x.b[i]
        if a == LESION and b == LESION:       # information perdue : mutation
            x.a[i] = x.b[i] = random.randrange(256)
        elif a == LESION: x.a[i] = b
        elif b == LESION: x.b[i] = a
        x.rep = i + 1

    def copier(self, x):
        n = len(x.a)
        if x.cop >= n: return
        v = x.a[x.cop] if x.a[x.cop] != LESION else x.b[x.cop]
        m = self.o.mutation
        r = random.random()
        if v == LESION or r < m: v = random.randrange(256)
        elif r < m * 1.25: x.cop += 1; return                 # octet oublié
        elif r < m * 1.5 and len(x.fils) < LMAX: x.fils.append(v)   # octet doublé
        if len(x.fils) < LMAX: x.fils.append(v)
        x.cop += 1

    def vivre(self, x, quota, nes):
        """Exécute le génome jusqu'à DORMIR ou épuisement du temps de calcul."""
        fait = 0
        while fait < quota and x.e > 0:
            n = len(x.a)
            if x.ip >= n: x.ip = 2
            v = x.a[x.ip]; x.ip += 1
            fait += 1; x.e -= 1
            if v == LESION: continue
            op = v % 16
            if op == SENTIR: x.acc = self.bit
            elif op == INVERSER: x.acc ^= 1
            elif op == RETENIR: x.mem = x.acc
            elif op == RAPPELER: x.acc = x.mem
            elif op == COMPARER: x.acc ^= x.mem
            elif op == PARIER: x.pari = x.acc
            elif op == REPARER:
                if self.o.reparation: self.reparer(x)
            elif op == COPIER: x.e -= 2; self.copier(x)
            elif op == DIVISER:
                if x.cop >= n:
                    if len(x.fils) < LMIN: x.fils, x.cop = [], 0
                    elif len(self.pop) + len(nes) < self.o.place:
                        x.e /= 2
                        nes.append(Organisme(x.fils, x.e, x.gen + 1))
                        x.fils, x.cop = [], 0
            elif op == DORMIR: break
            elif op == SI_VRAI and not x.acc: x.ip += 1
            elif op == SI_REPU and x.e < max(x.a[0], x.b[0]) * 8: x.ip += 1
            elif op == SI_FRAIS and self.ecart > max(x.a[1], x.b[1]) / 8: x.ip += 1
        return fait

    def avancer(self):
        o = self.o
        self.tour += 1
        if self.tour % 100 == 0: self.semer_hasard()
        quota = max(4, int(24 / (1 + self.ecart / 20)))
        p = o.usure * 2 ** min(self.ecart / 10, 5)
        nes, calculs = [], 0
        for x in self.pop:
            self.user(x, p)
            calculs += self.vivre(x, quota, nes)
            x.age += 1
        self.calculs += calculs
        self.ecart = self.chaleur.maj(self.tour, calculs)

        # Le dehors tranche les paris.
        self.bit = self.signal.lire()
        gagnants = [x for x in self.pop if x.pari == self.bit]
        part = min(40.0, o.soleil / len(gagnants)) if gagnants else 0
        for x in self.pop:
            if x.pari is None: continue
            x.paris += 1; self.fenetre[1] += 1
            if x.pari == self.bit:
                x.e = min(x.e + part, 4000); x.justes += 1; self.fenetre[0] += 1
            else: x.e -= part
            x.pari = None
        vivants = [x for x in self.pop if x.e > 0]
        self.morts += len(self.pop) - len(vivants)
        self.naissances += len(nes)
        self.pop = vivants + nes

    def genomes(self):
        return Counter(tuple(NOMS[v % 16] if v != LESION else "?" for v in x.a[2:]) for x in self.pop)

    def bilan(self):
        j, n = self.fenetre; self.fenetre = [0, 0]
        genomes = self.genomes()
        les = sum(v == LESION for x in self.pop for v in x.a + x.b)
        tot = sum(2 * len(x.a) for x in self.pop) or 1
        print(f"tour {self.tour:>8} | vivants {len(self.pop):>4} | gén. max {max((x.gen for x in self.pop), default=0):>4}"
              f" | justes {100*j/n if n else 0:5.1f}% | lésions {100*les/tot:4.1f}%"
              f" | +{self.chaleur.t - self.chaleur.ref:4.1f}°C | variantes {len(genomes)}", flush=True)
        return genomes


def main():
    p = argparse.ArgumentParser(description="Une bactérie informatique minimale.")
    p.add_argument("--source", choices=["duree", "jour", "bruit", "fichier"], default="duree")
    p.add_argument("--fichier", help="capteur à lire si --source fichier")
    p.add_argument("--tours", type=int, default=0, help="0 = sans fin")
    p.add_argument("--pause", type=float, default=0, help="secondes entre deux tours")
    p.add_argument("--soleil", type=float, default=2000)
    p.add_argument("--usure", type=float, default=0.001)
    p.add_argument("--mutation", type=float, default=0.003)
    p.add_argument("--place", type=int, default=400)
    p.add_argument("--depart", type=int, default=20)
    p.add_argument("--bilan", type=int, default=2000)
    p.add_argument("--graine", type=int, help="rejouer un même hasard")
    p.add_argument("--sans-reparation", dest="reparation", action="store_false")
    p.add_argument("--chaleur-simulee", action="store_true")
    o = p.parse_args()
    if o.source == "fichier" and not o.fichier: p.error("--source fichier demande --fichier")
    if o.graine is not None: random.seed(o.graine)
    m = Monde(o)
    print("chaleur :", m.chaleur.capteur or "simulée (aucun capteur utilisé)")
    try:
        while m.pop and (not o.tours or m.tour < o.tours):
            m.avancer()
            if m.tour % o.bilan == 0: m.bilan()
            if o.pause: time.sleep(o.pause)
    except KeyboardInterrupt:
        print()
    if not m.pop:
        print(f"EXTINCTION au tour {m.tour}. Naissances {m.naissances}, morts {m.morts}.")
        return
    if m.fenetre[1]: m.bilan()
    genomes = m.genomes()
    print(f"Naissances {m.naissances}, morts {m.morts}. Génomes les plus répandus :")
    for g, k in genomes.most_common(3): print(f"  x{k} : {' '.join(g)}")


if __name__ == "__main__":
    main()
