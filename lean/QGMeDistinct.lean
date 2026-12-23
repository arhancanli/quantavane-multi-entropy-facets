import QGMeMain

/-! # The five classes are different: no permutation of the six regions and no factor carries one into another -/

namespace QGMe
open Finset Function

/-- Partition numbers of the terms of the five inequalities. -/
def Js : Fin 5 → List ℕ := ![J1, J2, J3, J4, J5]
lemma aligned_all : ∀ k, aligned (Ineq k) (Js k) := by decide +kernel

lemma I_part (k : Fin 5) (j : ℕ) (hj : j < 202) : I k (part j) = (coef (Ineq k) (Js k) j : ℝ) := ofTerms_part (aligned_all k) j hj

/-- Number of nonzero coefficients. -/
noncomputable def terms (e : Setoid (Fin 6) → ℝ) : ℕ := by classical exact (univ.filter fun π => e π ≠ 0).card

lemma terms_eq (k : Fin 5) : terms (I k) = ((range 202).filter fun j => coef (Ineq k) (Js k) j ≠ 0).card := by
  classical
  unfold terms
  have h : (univ.filter fun π => I k π ≠ 0) = ((range 202).filter fun j => coef (Ineq k) (Js k) j ≠ 0).image part := by
    ext π
    simp only [mem_filter, mem_univ, true_and, mem_image, mem_range]
    constructor
    · intro hπ
      obtain ⟨j, hj, rfl⟩ := part_complete π (entropic_I k π hπ).ne_top
      rw [I_part k j hj] at hπ
      exact ⟨j, ⟨hj, by exact_mod_cast hπ⟩, rfl⟩
    · rintro ⟨j, ⟨hj, h⟩, rfl⟩
      rw [I_part k j hj]; exact_mod_cast h
  rw [h, card_image_of_injOn]
  intro a ha b hb hab
  exact nm_inj a b (mem_range.1 (mem_filter.1 ha).1) (mem_range.1 (mem_filter.1 hb).1) hab

/-- The numbers of terms of `I1, …, I5` are 11, 16, 16, 19, 22. -/
theorem terms_I (k : Fin 5) : terms (I k) = (![11, 16, 16, 19, 22] : Fin 5 → ℕ) k := by
  rw [terms_eq]; revert k; decide +kernel

lemma small_I2 : ∀ j < 202, coef (Ineq 1) (Js 1) j = 0 ∨ coef (Ineq 1) (Js 1) j = 1 ∨ coef (Ineq 1) (Js 1) j = -1 := by decide +kernel
lemma large_I3 : (∃ j < 202, coef (Ineq 2) (Js 2) j = 2) ∧ ∃ j < 202, coef (Ineq 2) (Js 2) j = 1 := by decide +kernel

lemma same_count : ∀ j k : Fin 5, j ≠ k → (![11, 16, 16, 19, 22] : Fin 5 → ℕ) j = (![11, 16, 16, 19, 22] : Fin 5 → ℕ) k →
    (j = 1 ∧ k = 2) ∨ (j = 2 ∧ k = 1) := by decide

/-- **The five classes are pairwise different.** -/
theorem classes_distinct (j k : Fin 5) (hjk : j ≠ k) :
    ¬ ∃ c : ℝ, c ≠ 0 ∧ ∃ σ : Equiv.Perm (Fin 6), ∀ π, I j π = c * lift σ (I k) π := by
  classical
  rintro ⟨c, hc, σ, h⟩
  have h1 : ∀ π, I j (Setoid.comap σ π) = c * I k π := fun π => by rw [h, lift_comap _ σ.surjective]
  have hs : ∀ π' : Setoid (Fin 6), Setoid.comap σ (Setoid.comap σ.symm π') = π' := fun π' => by
    rw [← Setoid.comap_comp, σ.symm_comp_self, Setoid.comap_id]
  have h2 : terms (I j) = terms (I k) := by
    unfold terms
    have : (univ.filter fun π => I j π ≠ 0) = (univ.filter fun π => I k π ≠ 0).image (Setoid.comap σ) := by
      ext π
      simp only [mem_filter, mem_univ, true_and, mem_image]
      constructor
      · intro hπ
        refine ⟨Setoid.comap σ.symm π, fun h0 => hπ ?_, hs π⟩
        rw [← hs π, h1, h0, mul_zero]
      · rintro ⟨ρ, hρ, rfl⟩
        rw [h1]; exact mul_ne_zero hc hρ
    rw [this, card_image_of_injective _ (Setoid.comap_injective σ σ.surjective)]
  rw [terms_I, terms_I] at h2
  have h3 := same_count j k hjk h2
  have a2 : ∀ π, I 1 π = 0 ∨ I 1 π = 1 ∨ I 1 π = -1 := by
    intro π
    by_cases hπ : I 1 π = 0
    · exact Or.inl hπ
    · obtain ⟨i, hi, rfl⟩ := part_complete π (entropic_I 1 π hπ).ne_top
      rw [I_part 1 i hi]
      rcases small_I2 i hi with h | h | h <;> rw [h] <;> simp
  obtain ⟨⟨a, ha, ha'⟩, b, hb, hb'⟩ := large_I3
  have a3 : I 2 (part a) = 2 := by rw [I_part 2 a ha, ha']; norm_num
  have b3 : I 2 (part b) = 1 := by rw [I_part 2 b hb, hb']; norm_num
  rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have e1 := h1 (part a); have e2 := h1 (part b)
    rw [a3] at e1; rw [b3] at e2
    rcases a2 (Setoid.comap σ (part a)) with h | h | h <;> rcases a2 (Setoid.comap σ (part b)) with h' | h' | h' <;>
      rw [h] at e1 <;> rw [h'] at e2 <;> first | (exact hc (by linarith)) | linarith
  · have e1 := h1 (Setoid.comap σ.symm (part a)); have e2 := h1 (Setoid.comap σ.symm (part b))
    rw [hs, a3] at e1; rw [hs, b3] at e2
    rcases a2 (Setoid.comap σ.symm (part a)) with h | h | h <;> rcases a2 (Setoid.comap σ.symm (part b)) with h' | h' | h' <;>
      rw [h] at e1 <;> rw [h'] at e2 <;> linarith

end QGMe

#print axioms QGMe.terms_I
#print axioms QGMe.classes_distinct
