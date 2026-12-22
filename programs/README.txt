Programs for "Facets shared by the holographic entropy cone and the multi-entropy cone" (Arhan Canli, Quantavane)
https://github.com/arhancanli/quantavane-multi-entropy-facets

Python 3. verify.py needs only the standard library, the others need numpy. All calculations use exact integers; ranks are computed modulo a
prime, which can only make them too small. The six regions are A, B, C, D, E and the purifier O. The classes 1 to 5 are I_1 to I_5 of the paper.
Run from this folder. The times were measured on a busy laptop. The lines below each program are the last lines it printed there.

1. python3 verify.py all          (or one class: python3 verify.py 1)          under a minute
   The proof of Theorem 1 (b). For each class: a contraction map (the inequality holds), 201 graphs with equality, all multiway cuts by complete
   enumeration, and linear independence of the 201 vectors in 202 coordinates. Without an argument it prints how to use it.
     class 5 terms 22 contraction map on 1024 strings: found and checked
       201 graphs, all with e = 0, at most 2 internal vertices, weights at most 4 ; independent mod 2147483647 ; a graph with e = 12 > 0.  facet: ACCEPTED
     ALL ACCEPTED

2. python3 independent_check.py CLASS [LABEL] [SECONDS]          about 10 to 30 seconds, with LABEL up to two minutes
   A second program, written separately, without the code or the graphs of the others. It types the inequalities in again, uses its own random graphs, computes the cuts by
   messages on trees and once more by enumeration, and finds the rank of the vectors with equality: 201 is needed for a facet.
   With LABEL it also splits that region in two and computes the rank for seven regions: 875 is needed.
   python3 independent_check.py 1
     class 1 | random graphs 24400 , tight 13245 , with e < 0: 0 | rank of the tight vectors 201 of 201 | 6.2s
   python3 independent_check.py 2
     class 2 | random graphs 198000 , tight 85937 , with e < 0: 0 | rank of the tight vectors 201 of 201 | 13.0s
   python3 independent_check.py 3
     class 3 | random graphs 52800 , tight 23962 , with e < 0: 0 | rank of the tight vectors 201 of 201 | 7.8s
   python3 independent_check.py 4
     class 4 | random graphs 100000 , tight 46750 , with e < 0: 0 | rank of the tight vectors 201 of 201 | 11.2s
   python3 independent_check.py 5
     class 5 | random graphs 546000 , tight 221278 , with e < 0: 0 | rank of the tight vectors 201 of 201 | 27.3s
   python3 independent_check.py 1 A
     class 1 with label A split | graphs 2926 , all tight, absorption lemma checked on 2926 | rank at 7 labels 875 of 875 | 16.2s
   python3 independent_check.py M1 4
     class M1 | random graphs 78400 , tight 58181 , with e < 0: 0 | rank of the tight vectors 198 of 201 | 7.1s
   python3 independent_check.py M2 4
     class M2 | random graphs 78000 , tight 45365 , with e < 0: 0 | rank of the tight vectors 198 of 201 | 8.3s
   python3 independent_check.py S 4
     class S | random graphs 76400 , tight 68493 , with e < 0: 0 | rank of the tight vectors 200 of 201 | 7.7s

3. python3 lift7.py CLASS          (or all)          about 25 seconds for each class
   Test of the lifting theorem from six to seven regions with the graphs of its proof only. The purifier is split.
     class 1 rank at 7 labels 875 of 875 ; independent graphs from the two steps {'step1': 597, 'step2': 278} ; 21.6 s
     class 2 rank at 7 labels 875 of 875 ; independent graphs from the two steps {'step1': 597, 'step2': 278} ; 22.4 s
     class 3 rank at 7 labels 875 of 875 ; independent graphs from the two steps {'step1': 572, 'step2': 303} ; 21.2 s
     class 4 rank at 7 labels 875 of 875 ; independent graphs from the two steps {'step1': 601, 'step2': 274} ; 24.1 s
     class 5 rank at 7 labels 875 of 875 ; independent graphs from the two steps {'step1': 582, 'step2': 293} ; 22.5 s
     ALL RANKS 875 OF 875

4. python3 small.py          about 5 seconds
   The cones of Ju and Zhao for n = 3 and n = 4 once more: a multicontraction map for each class of inequalities, all extreme rays, a graph for every ray.
     F_4.1 + F_4.3 = monogamy
     ALL CHECKS PASSED

Files
   cert_1.json ... cert_5.json                  the five inequalities and 201 graphs for each; read by verify.py
   map_5.json                                   the contraction map for class 5, one number for each of the 1024 strings (for the other classes verify.py finds the map)
   lift_graphs_1.json ... lift_graphs_5.json    201 graphs for each class in which at most one internal vertex is joined to O; read by lift7.py
   mecone.py                                    routines used by lift7.py and small.py

The programs check six and seven regions. The statement for all larger numbers of regions is proved in the paper.
