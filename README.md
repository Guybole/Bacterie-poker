# La première bactérie informatique qui joue au poker

> D'où vient la communication, la vie, le rapport entre le déchet et le sens ? Ce n'est pas encore
> exploitable, mais ça fait au moins signe à quelqu'un d'autre, que je ne connais pas encore, qu'un
> autre inconnu réfléchit aux mêmes questions que chaque enfant se pose un jour, et prend la
> question au sérieux.
>
> Guy Nielsen

De petits programmes qui ont faim, s'usent, se réparent, se copient avec des erreurs et meurent.
On ne leur donne aucun but. On regarde ce qui apparaît.

*Tiny self-copying programs with energy, wear, repair and death. No goal is given to them.
In one run, a population without any "speak" instruction turned the smell of its own repair
waste into a majority vote. Code and notes are in French.*

Idées et direction : **Guy Nielsen**. Code écrit avec **Claude** (Anthropic), le 24 décembre 2026,
au fil d'une conversation partie des fourmis.

## L'idée

Un programme persiste par défaut, un vivant disparaît par défaut. Ici, **exister coûte**. L'énergie
est du temps de calcul, la matière est de la place, et prédire un signal extérieur nourrit.

Les organismes vivent dans une machine virtuelle. Ils n'ont accès ni aux fichiers, ni au réseau,
ni au système.

## Les quatre programmes

| Fichier | Ce qu'il ajoute |
|---|---|
| `bacterie.py` | métabolisme, usure, réparation, chaleur, copie imparfaite |
| `bacterie_poker.c` | nids, cartes privées, parole payante, familles, croisements |
| `bacterie_traces.c` | plus de parole : chaque geste laisse une odeur |
| `bacterie_epingles.c` | matière finie, chimie inerte, génome qui se replie |

```
gcc -O2 -o bacterie_poker    bacterie_poker.c    -lm
gcc -O2 -o bacterie_traces   bacterie_traces.c   -lm
gcc -O2 -o bacterie_epingles bacterie_epingles.c -lm
```

Prévu pour Linux. `--aide` affiche les options (`--help` pour le programme Python).

## Ce qu'on a observé

### 1. Parler vrai s'impose quand on ne peut plus survivre seul

Quatre familles écrites à la main s'affrontent. Se tromper coûte 250 : les solitaires gagnent.
Se tromper coûte 280 : les franches gagnent (3 essais sur 3 dans chaque cas).

```
./bacterie_poker --graine 1 --chaleur-simulee --donnes 12000 --mise 250
./bacterie_poker --graine 1 --chaleur-simulee --donnes 12000
```

### 2. Des muettes inventent un vote

Celles qui voient 0 parient et se réparent aussitôt. Celles qui voient 1 attendent, puis comparent
l'odeur de la réparation à une odeur que toutes émettent. L'odeur du travail est devenue un vote.
Celles qui flairent trouvent juste à 76 %, contre 60 % pour une carte seule.

```
./bacterie_traces --graine 2 --chaleur-simulee --donnes 34000 --bilan 2000
./bacterie_traces --graine 2 --chaleur-simulee --donnes 34000 --bilan 1000 --couper 30001
```

La seconde commande supprime les odeurs à la donne 30 001 : la population s'éteint.
**C'est arrivé dans 1 monde sur 13** avec ces réglages.

### 3. Un recyclage apparaît

L'ancêtre ne fait aucun geste de calcul. Quand calcul et réparation redonnent ensemble de la matière
assimilable, 2 à 81 % des bactéries finissent par calculer, contre 2 à 6 % sans cette réaction
(6 mondes de chaque côté).

```
./bacterie_epingles --graine 2 --chaleur-simulee --donnes 12000 --bilan 1000 --pluie 0.01
./bacterie_epingles --graine 2 --chaleur-simulee --donnes 12000 --bilan 1000 --pluie 0.01 --sans-recyclage
```

### 4. Les épingles deviennent indispensables sans être avantageuses

Fermées presque tout le temps, elles font taire un morceau du génome. Les retirer à la donne 12 001
fait baisser la population dans 8 mondes sur 8 (37 % en moyenne, 1 000 donnes plus tard). Pourtant,
les mondes qui n'en ont jamais eu se portent presque aussi bien.

```
./bacterie_epingles --graine 5 --chaleur-simulee --donnes 13000 --bilan 1000
./bacterie_epingles --graine 5 --chaleur-simulee --donnes 13000 --bilan 1000 --couper-epingles 12001
```

## Ce qui a échoué, et ce que ça ne prouve pas

- Les réglages ont été **cherchés** : dans la plupart des mondes essayés, il ne se passe rien
  de social, ou tout s'éteint.
- L'ancêtre est écrit à la main. Rien ici ne dit comment la vie commence.
- Sans temps de diffusion des odeurs, écouter les autres rend moins juste : tout le nid copie
  la même erreur.
- Les menteuses de `bacterie_poker.c` sont naïves : elles trompent aussi leurs sœurs.
- La boucle espérée (air, forme, activité, air) est apparue dans un monde, mais la retirer n'y
  change rien. Elle n'est donc pas démontrée.
- L'effet des croisements n'a pas été mesuré.
- Peu de répétitions, aucune analyse statistique. Ce sont des pistes, pas des conclusions.

`--graine` rejoue le même hasard. Une autre machine ou un autre compilateur peut donner
un déroulement différent.

## Avant nous

Ce travail s'inscrit dans la vie artificielle, notamment *Tierra* (Thomas Ray) et *Avida*, et doit
beaucoup aux circuits évolués d'Adrian Thompson. Nous n'avons pas fait de recherche bibliographique
complète.

## Licence

AGPL-3.0 ou ultérieure, voir `LICENSE`. Chacun peut utiliser, étudier, modifier et partager ce code.
Qui en distribue une version modifiée, ou la propose à travers un réseau, doit en partager le code
aux mêmes conditions.
