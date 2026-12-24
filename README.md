# Facets shared by the holographic entropy cone and the multi-entropy cone

**Arhan Canli** (Quantavane). Preprint, December 2026: [`paper/main.pdf`](paper/main.pdf). Version 1.4. Main results proved in Lean 4. Not peer reviewed.

In holography the entropies of the regions of a boundary state are areas of minimal surfaces, and they obey linear inequalities. The independent ones are the facets of the *holographic entropy cone*. Ju and Zhao
([arXiv 2606.15173](https://arxiv.org/abs/2606.15173)) enlarged this cone: they added a multi-entropy for every partition of the n regions (purifier included) into three or more blocks. For n = 3 and 4 they found that every facet of
the old cone is a sum of several facets of the new one, and conjectured that this is general: on a facet of the old cone the multi-entropies should obey additional linear relations (a loss of rank).

**Theorem.**
- For n = 3, 4, 5 this is true: no facet of the entropy cone is a facet of the multi-entropy cone.
- For n = 6 (five parties and a purifier) it fails. Exactly five of the eight classes of facets of the entropy cone, among them the cyclic five-party inequality, are facets of both cones. When one of them is saturated, the entropies and
  multi-entropies obey no linear relation other than the inequality itself.
- For every n > 6 it fails too: each of the five gives shared facets for all larger n.

**What is not contradicted.** Formula (4.1) of Ju and Zhao writes an entropy facet as a positive combination of multi-entropy facets. Read literally it holds for every valid inequality, with one term if the inequality is itself a facet. What fails from
six regions on is the loss of rank, that is, the statement that more than one facet is needed. Their second conjecture, on balance, is not touched.

**Credit.** The cone, its description by graphs, the inequalities F4.1 and F4.3, the decompositions used for n ≤ 5 and the question are due to Ju and Zhao; F4.1 and F4.3 were found independently by Balasubramanian, Chan, Kang, Murdia and Ross
([arXiv 2606.00210](https://arxiv.org/abs/2606.00210)). X.-X. Ju told us on 24 December 2026 that this result has been known to them since October 2026 (unpublished). Their work is independent of ours. Proved here are the five shared facets and the theorem that lifts them to every larger n. We found no earlier published answer; the paper says what we searched and what we did not. If you know one, please open an issue
and it will be credited.

For n = 5, X.-X. Ju and E. Root have published a [database](https://github.com/CommitionerJ/Holographic-Multi-Entropy-Cone) with 73,668 certified classes of facets of the multi-entropy cone (December 2026). Version 1.3 added this reference, and version 1.4 adds the credit to X.-X. Ju above; the results and the proofs have not changed.

**Open.** For seven or more regions we do not know whether every facet of the entropy cone other than subadditivity and monogamy is shared.

## Checked by Lean
The theorem is formalised in Lean 4 with Mathlib, with only the three standard axioms (folder `lean`; [public build](https://github.com/arhancanli/quantavane-multi-entropy-facets/actions/workflows/lean.yml) with a replay through Lean's kernel).

| Statement | Lean name | Assumes |
|---|---|---|
| the five inequalities hold for all graphs | `QGMe.I1_holds` to `QGMe.I5_holds` | nothing |
| six regions: each of the five is a facet of both cones, dimensions 202 and 201 | `QGMe.five_shared_facets` | nothing |
| when one is saturated, no other linear relation holds | `QGMe.no_other_relation` | nothing |
| the same for every larger number of regions | `QGMe.lifted_facets`, `QGMe.shared_facet_exists` | nothing |
| subadditivity and monogamy are never facets of the multi-entropy cone | `QGMe.subadditivity_not_facet`, `QGMe.monogamy_not_facet` | nothing |
| three to five regions: no shared facet | `QGMe.none_shared` | the published list of facets of the entropy cone |
| six regions: exactly these five classes | `QGMe.exactly_five` | the published list of facets of the entropy cone |

Not in Lean: the lists of facets of the entropy cone (assumed where the table says so), the ranks for subadditivity and monogamy, and the renaming that turns the first inequality into the cyclic one. What Lean cannot check is whether the definitions say what they should: see `Graph`, `S`, `multiEntropyCone`, `entropyCone` and `IsFacet` in `lean/QGMeDefs.lean`.

## Check it yourself
`cd programs && python3 verify.py all` (standard library only, under a minute) ends with `ALL ACCEPTED`. For each of the five inequalities it proves the inequality, checks 201 small graphs that saturate it, with all multiway cuts by complete
enumeration, and checks that their vectors are linearly independent in the space of 202 entropies and multi-entropies. The other programs are described in [`programs/README.txt`](programs/README.txt). The lifting theorem is proved by hand in the paper and tested from six to
seven regions by program.

## Use of AI
AI tools were used for assistance in all parts of this work: finding and writing the proof, the programs, the literature search, the internal checks and the text. The author takes responsibility for the content.
Nobody outside the project has checked it yet.

## Licence
Copyright (c) 2026 Arhan Canli (Quantavane). Text: CC BY 4.0 (`LICENSE`). Programs and data: MIT (`LICENSE-CODE`).
