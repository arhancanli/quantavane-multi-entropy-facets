import QGMeC1
import QGMeC2
import QGMeC3
import QGMeC4
import QGMeC5

/-! # Facets shared by the holographic entropy cone and the multi-entropy cone: final statements

`L` is a finite set of regions, purifier included. `S G π` is the least weight of a multiway cut of the graph `G` that induces the
partition `π`. `multiEntropyCone L` is the set of the vectors `(S G π)` over all partitions with at least two blocks, `entropyCone L`
the same with exactly two blocks. `IsFacet C e`: `e ≥ 0` on `C` and the face `e = 0` has one dimension less than `C`. -/

namespace QGMe
open Finset Module Function

variable {L : Type}

/-- The five inequalities. -/
def Ineq : Fin 5 → List (ℤ × Finset (Fin 6)) := ![I1, I2, I3, I4, I5]
/-- As functionals. -/
noncomputable def I (k : Fin 5) : Setoid (Fin 6) → ℝ := ofTerms (Ineq k)

theorem good_I : ∀ k, Good (I k) := by
  intro k; fin_cases k
  exacts [good1, good2, good3, good4, good5]

lemma entropic_I (k : Fin 5) : Entropic (I k) := by
  apply entropic_ofTerms
  revert k; decide +kernel

/-- There are 202 partitions of six regions into at least two blocks. -/
theorem card_six : Fintype.card {π : Setoid (Fin 6) // π ≠ ⊤} = 202 := by
  have h3 : ∀ k < 202, ¬ (nm k 0 = nm k 1 ∧ nm k 0 = nm k 2 ∧ nm k 0 = nm k 3 ∧ nm k 0 = nm k 4 ∧ nm k 0 = nm k 5) := by
    decide +kernel
  have h4 : ∀ k < 202, part k ≠ ⊤ := fun k hk h => h3 k hk (by
    have h8 : ∀ a b, part k a b := by rw [h]; exact fun _ _ => trivial
    exact ⟨h8 0 1, h8 0 2, h8 0 3, h8 0 4, h8 0 5⟩)
  let f : Fin 202 → {π : Setoid (Fin 6) // π ≠ ⊤} := fun k => ⟨part k.1, h4 k.1 k.2⟩
  have hf : Bijective f := by
    constructor
    · intro a b h
      exact Fin.ext (nm_inj _ _ a.2 b.2 (Subtype.ext_iff.1 h))
    · rintro ⟨π, hπ⟩
      obtain ⟨k, hk, h⟩ := part_complete π hπ
      exact ⟨⟨k, hk⟩, Subtype.ext h⟩
  rw [← Fintype.card_of_bijective hf, Fintype.card_fin]

/-- **Theorem 1 (b), the five shared facets.** For six regions each of `I1, …, I5` is a facet of the multi-entropy cone and of the
entropy cone. The cone has dimension 202, the face has dimension 201 and spans the whole hyperplane `I k = 0`. -/
theorem five_shared_facets (k : Fin 5) :
    IsFacet (multiEntropyCone (Fin 6)) (fun π => I k π.1) ∧ IsFacet (entropyCone (Fin 6)) (fun π => I k π.1) ∧
    Submodule.span ℝ {x ∈ multiEntropyCone (Fin 6) | pair (fun π => I k π.1) x = 0} = LinearMap.ker (pair fun π => I k π.1) ∧
    finrank ℝ (Submodule.span ℝ (multiEntropyCone (Fin 6))) = 202 ∧
    finrank ℝ (Submodule.span ℝ {x ∈ multiEntropyCone (Fin 6) | pair (fun π => I k π.1) x = 0}) = 201 := by
  obtain ⟨h1, h2, h3⟩ := (good_I k).facet_multi
  have h4 : finrank ℝ (Submodule.span ℝ (multiEntropyCone (Fin 6))) = 202 := by
    rw [h3, finrank_top, finrank_fintype_fun_eq_card, card_six]
  exact ⟨h1, (good_I k).facet_entropy (entropic_I k), h2, h4, by have := h1.2; omega⟩

/-- **No loss of rank.** If a linear relation between entropies and multi-entropies holds for all graphs that saturate `I k`, it is a
multiple of `I k = 0`. -/
theorem no_other_relation (k : Fin 5) (φ : Setoid (Fin 6) → ℝ)
    (h : ∀ G : Graph (Fin 6), ∑ π, I k π * S G π = 0 → ∑ π, φ π * S G π = 0) : ∃ c : ℝ, ∀ π, π ≠ ⊤ → φ π = c * I k π :=
  (good_I k).rigid φ h

/-- **Theorem 1 (c).** For any finite set `L` of regions and any grouping `p` of `L` into six groups, the lift of each of `I1, …, I5` is
a facet of the multi-entropy cone and of the entropy cone of `L`, and the face spans the whole hyperplane. -/
theorem lifted_facets [Finite L] [Nonempty L] (k : Fin 5) (p : L → Fin 6) (hp : Surjective p) :
    IsFacet (multiEntropyCone L) (fun π => lift p (I k) π.1) ∧ IsFacet (entropyCone L) (fun π => lift p (I k) π.1) ∧
    Submodule.span ℝ {x ∈ multiEntropyCone L | pair (fun π => lift p (I k) π.1) x = 0}
      = LinearMap.ker (pair fun π => lift p (I k) π.1) ∧
    Submodule.span ℝ (multiEntropyCone L) = ⊤ := by
  have h := Good.lift_all _ L rfl _ _ p hp (good_I k)
  obtain ⟨h1, h2, h3⟩ := h.facet_multi
  exact ⟨h1, h.facet_entropy ((entropic_I k).lift p hp), h2, h3⟩

/-- For every `N ≥ 6` the two cones share a facet that is an entropy inequality. -/
theorem shared_facet_exists (N : ℕ) (hN : 6 ≤ N) : ∃ e : Setoid (Fin N) → ℝ, Entropic e ∧
    IsFacet (multiEntropyCone (Fin N)) (fun π => e π.1) ∧ IsFacet (entropyCone (Fin N)) (fun π => e π.1) := by
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  let p : Fin N → Fin 6 := fun i => ⟨min i.1 5, by omega⟩
  have hp : Surjective p := fun j => ⟨⟨j.1, by omega⟩, Fin.ext (by show min j.1 5 = j.1; omega)⟩
  exact ⟨_, (entropic_I 0).lift p hp, (lifted_facets 0 p hp).1, (lifted_facets 0 p hp).2.1⟩

/-! ### Parts (a) and (b) relative to the known lists of facets of the entropy cone -/

lemma IsFacet.smul {ι : Type} [Fintype ι] {C : Set (ι → ℝ)} {e : ι → ℝ} (h : IsFacet C e) (c : ℝ) (hc : 0 < c) :
    IsFacet C (fun i => c * e i) := by
  have h1 : ∀ x, pair (fun i => c * e i) x = c * pair e x := by
    intro x; simp only [pair_apply, mul_sum, mul_assoc]
  have h2 : {x ∈ C | pair (fun i => c * e i) x = 0} = {x ∈ C | pair e x = 0} := by
    ext x; simp only [Set.mem_setOf_eq, h1, mul_eq_zero, hc.ne', false_or]
  refine ⟨fun x hx => by rw [h1]; exact mul_nonneg hc.le (h.1 x hx), ?_⟩
  rw [h2]; exact h.2

lemma IsFacet.of_smul {ι : Type} [Fintype ι] {C : Set (ι → ℝ)} {e e' : ι → ℝ} (c : ℝ) (hc : 0 < c)
    (he : ∀ i, e i = c * e' i) (h : IsFacet C e) : IsFacet C e' := by
  have h1 := h.smul c⁻¹ (inv_pos.2 hc)
  have h2 : (fun i => c⁻¹ * e i) = e' := by funext i; rw [he, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
  rwa [h2] at h1

lemma entropic_co {ρ : Setoid L} (h : TwoBlocks ρ) : Entropic (co ρ) := by
  classical
  intro π hπ
  by_cases hh : π = ρ
  · rw [hh]; exact h
  · exact absurd (if_neg hh) hπ
lemma Entropic.add {e e' : Setoid L → ℝ} (h : Entropic e) (h' : Entropic e') : Entropic (e + e') := by
  intro π hπ
  by_cases h1 : e π = 0
  · exact h' π fun h2 => hπ (by simp [h1, h2])
  · exact h π h1
lemma Entropic.sub {e e' : Setoid L → ℝ} (h : Entropic e) (h' : Entropic e') : Entropic (e - e') := by
  intro π hπ
  by_cases h1 : e π = 0
  · exact h' π fun h2 => hπ (by simp [h1, h2])
  · exact h π h1
lemma twoBlocks_bl {n : ℕ} (f : Fin n → ℕ) (h : ∃ i j, ¬ f i = f j ∧ ∀ k, f k = f i ∨ f k = f j) : TwoBlocks (bl f) := h

lemma entropic_SA : Entropic SA := by
  unfold SA
  exact ((entropic_co (twoBlocks_bl _ (by decide))).add (entropic_co (twoBlocks_bl _ (by decide)))).sub
    (entropic_co (twoBlocks_bl _ (by decide)))
lemma entropic_MMI : Entropic MMI := by
  unfold MMI
  exact ((((((entropic_co (twoBlocks_bl _ (by decide))).add (entropic_co (twoBlocks_bl _ (by decide)))).add
    (entropic_co (twoBlocks_bl _ (by decide)))).sub (entropic_co (twoBlocks_bl _ (by decide)))).sub
    (entropic_co (twoBlocks_bl _ (by decide)))).sub (entropic_co (twoBlocks_bl _ (by decide)))).sub
    (entropic_co (twoBlocks_bl _ (by decide)))

/-- `e` is subadditivity or monogamy for some grouping of the regions, up to a positive factor. -/
def IsSAorMMI [Finite L] (e : {π : Setoid L // TwoBlocks π} → ℝ) : Prop :=
  (∃ c > 0, ∃ p : L → Fin 3, Surjective p ∧ ∀ π, e π = c * lift p SA π.1) ∨
  (∃ c > 0, ∃ p : L → Fin 4, Surjective p ∧ ∀ π, e π = c * lift p MMI π.1)

/-- `e` is one of `I1, …, I5` after a permutation of the six regions, up to a positive factor. -/
def IsOneOfFive (e : {π : Setoid (Fin 6) // TwoBlocks π} → ℝ) : Prop :=
  ∃ c > 0, ∃ k, ∃ σ : Equiv.Perm (Fin 6), ∀ π, e π = c * lift σ (I k) π.1

lemma extend_eq [Finite L] {e e' : Setoid L → ℝ} (h : Entropic e) (h' : Entropic e') (c : ℝ)
    (hh : ∀ π : {π : Setoid L // TwoBlocks π}, e π.1 = c * e' π.1) (π : Setoid L) : e π = c * e' π := by
  by_cases h2 : TwoBlocks π
  · exact hh ⟨π, h2⟩
  · rw [show e π = 0 from by_contra fun h3 => h2 (h π h3), show e' π = 0 from by_contra fun h3 => h2 (h' π h3), mul_zero]

/-- Subadditivity and monogamy, for any grouping of any number of regions, are not facets of the multi-entropy cone. -/
theorem not_facet_of_SA_or_MMI [Finite L] [Nonempty L] (e : Setoid L → ℝ) (he : Entropic e)
    (h : IsSAorMMI (L := L) fun π => e π.1) : ¬ IsFacet (multiEntropyCone L) (fun π => e π.1) := by
  rintro hf
  rcases h with ⟨c, hc, p, hp, h⟩ | ⟨c, hc, p, hp, h⟩
  · exact subadditivity_not_facet p hp
      (IsFacet.of_smul c hc (fun π => extend_eq he (entropic_SA.lift p hp) c h π.1) hf)
  · exact monogamy_not_facet p hp
      (IsFacet.of_smul c hc (fun π => extend_eq he (entropic_MMI.lift p hp) c h π.1) hf)

/-- **Theorem 1 (a).** If every facet of the entropy cone of `L` is subadditivity or monogamy for some grouping, then no facet of the
entropy cone is a facet of the multi-entropy cone. The hypothesis `list` is the known classification for three to five regions
(Hayden, Headrick, Maloney; Bao et al.); it is not proved here. -/
theorem none_shared [Finite L] [Nonempty L]
    (list : ∀ e : {π : Setoid L // TwoBlocks π} → ℝ, IsFacet (entropyCone L) e → IsSAorMMI e)
    (e : Setoid L → ℝ) (he : Entropic e) (h : IsFacet (entropyCone L) (fun π => e π.1)) :
    ¬ IsFacet (multiEntropyCone L) (fun π => e π.1) :=
  not_facet_of_SA_or_MMI e he (list _ h)

/-- **Theorem 1 (b), exactly five classes.** If every facet of the entropy cone of six regions is subadditivity, monogamy or one of
`I1, …, I5` after a permutation, then a facet of the entropy cone is a facet of the multi-entropy cone exactly if it is one of the five.
The hypothesis `list` is the classification of Hernández-Cuenca; it is not proved here, and only `→` uses it. -/
theorem exactly_five
    (list : ∀ e : {π : Setoid (Fin 6) // TwoBlocks π} → ℝ, IsFacet (entropyCone (Fin 6)) e → IsSAorMMI e ∨ IsOneOfFive e)
    (e : Setoid (Fin 6) → ℝ) (he : Entropic e) (h : IsFacet (entropyCone (Fin 6)) (fun π => e π.1)) :
    IsFacet (multiEntropyCone (Fin 6)) (fun π => e π.1) ↔ IsOneOfFive (fun π => e π.1) := by
  constructor
  · intro hf
    exact (list _ h).resolve_left fun hh => not_facet_of_SA_or_MMI e he hh hf
  · rintro ⟨c, hc, k, σ, hh⟩
    have h1 := (lifted_facets k σ σ.surjective).1.smul c hc
    have h2 : (fun π : {π : Setoid (Fin 6) // π ≠ ⊤} => e π.1) = fun π => c * lift σ (I k) π.1 :=
      funext fun π => extend_eq he ((entropic_I k).lift σ σ.surjective) c hh π.1
    rw [h2]; exact h1

end QGMe

#print axioms QGMe.coneOn_convex
#print axioms QGMe.I1_holds
#print axioms QGMe.I2_holds
#print axioms QGMe.I3_holds
#print axioms QGMe.I4_holds
#print axioms QGMe.I5_holds
#print axioms QGMe.five_shared_facets
#print axioms QGMe.no_other_relation
#print axioms QGMe.Good.split
#print axioms QGMe.lifted_facets
#print axioms QGMe.shared_facet_exists
#print axioms QGMe.subadditivity_not_facet
#print axioms QGMe.monogamy_not_facet
#print axioms QGMe.none_shared
#print axioms QGMe.exactly_five
