import QGMeDefs
import Mathlib.Logic.Equiv.Option
import Mathlib.Order.Interval.Set.Infinite

/-! # The lifting theorem: splitting a region of a shared facet gives a shared facet -/

namespace QGMe
open Finset Module Function
open scoped Classical

variable {L L' K : Type}

/-- What the lifting theorem needs and gives. `bal`: superbalance, `e` vanishes on every Bell pair.
`five`: at least five nonzero coefficients. `rigid`: a functional that vanishes on all tight graphs is a multiple of `e`. -/
structure Good [Finite L] (e : Setoid L → ℝ) : Prop where
  valid : ∀ G : Graph L, 0 ≤ dot e (S G)
  pos : ∃ G : Graph L, 0 < dot e (S G)
  rigid : ∀ φ : Setoid L → ℝ, (∀ G : Graph L, dot e (S G) = 0 → dot φ (S G) = 0) →
    ∃ c : ℝ, ∀ π, π ≠ ⊤ → φ π = c * e π
  bal : ∀ i j, dot e (S (bell i j 1 zero_le_one)) = 0
  five : ∃ s : Finset (Setoid L), 5 ≤ s.card ∧ ∀ π ∈ s, π ≠ ⊤ ∧ e π ≠ 0

/-! ### Splitting a boundary vertex -/

/-- New place of the vertices when `z` becomes internal. -/
noncomputable def place (z : L) {I : Type} : L ⊕ I → Option L ⊕ Option I :=
  Sum.elim (fun l => if l = z then Sum.inr none else Sum.inl (some l)) (fun i => Sum.inr (some i))

/-- The boundary vertex `z` becomes an internal vertex `none`, joined to the new boundary vertices `some z` and `none` by
edges of weights `a` and `b`. -/
noncomputable def split (G : Graph L) (z : L) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : Graph (Option L) where
  I := Option G.I
  E := G.E ⊕ Bool
  src := Sum.elim (fun e => place z (G.src e)) (fun _ => Sum.inr none)
  tgt := Sum.elim (fun e => place z (G.tgt e)) (fun t => Sum.inl (if t = true then some z else none))
  w := Sum.elim G.w (fun t => if t = true then a else b)
  w_nonneg := by
    rintro (e | t)
    · exact G.w_nonneg e
    · cases t
      · exact hb
      · exact ha

lemma elim_place (z : L) {I : Type} (g : Option L → K) (c : Option I → K) (v : L ⊕ I) :
    Sum.elim g c (place z v) = Sum.elim (update (g ∘ some) z (c none)) (c ∘ some) v := by
  rcases v with l | i
  · by_cases h : l = z
    · subst h; simp [place]
    · simp [place, h]
  · rfl

lemma cost_split (G : Graph L) (z : L) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (g : Option L → K) (c : Option G.I → K) :
    cost (split G z a b ha hb) g c = cost G (update (g ∘ some) z (c none)) (c ∘ some)
      + (cutw (c none) (g (some z)) a + cutw (c none) (g none) b) := by
  have h : cost (split G z a b ha hb) g c = ∑ e : G.E ⊕ Bool,
      cutw (Sum.elim g c (Sum.elim (fun e => place z (G.src e)) (fun _ => Sum.inr none) e))
        (Sum.elim g c (Sum.elim (fun e => place z (G.tgt e)) (fun t => Sum.inl (if t = true then some z else none)) e))
        (Sum.elim G.w (fun t => if t = true then a else b) e) := rfl
  rw [h, Fintype.sum_sum_type, Fintype.sum_bool]
  simp only [Sum.elim_inl, Sum.elim_inr, elim_place]
  rfl

section
variable [Finite L] [Nonempty L]

lemma split_le (G : Graph L) (z : L) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (g : Option L → K) (k : K) :
    S (split G z a b ha hb) (Setoid.ker g) ≤ S G (Setoid.ker (update (g ∘ some) z k))
      + (cutw k (g (some z)) a + cutw k (g none) b) := by
  obtain ⟨c, hc⟩ := S_ex G (update (g ∘ some) z k)
  rw [← hc]
  exact (S_le (split G z a b ha hb) g (fun o => Option.elim o k c)).trans (le_of_eq (cost_split G z a b ha hb g _))

lemma split_ex (G : Graph L) (z : L) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (g : Option L → K) :
    ∃ k, S G (Setoid.ker (update (g ∘ some) z k)) + (cutw k (g (some z)) a + cutw k (g none) b)
      ≤ S (split G z a b ha hb) (Setoid.ker g) := by
  obtain ⟨c, hc⟩ := S_ex (split G z a b ha hb) g
  refine ⟨c none, ?_⟩
  rw [← hc]
  refine le_trans ?_ (le_of_eq (cost_split G z a b ha hb g c).symm)
  exact add_le_add (S_le G _ (c ∘ some)) le_rfl

lemma ker_update (π' : Setoid (Option L)) (z : L) (x : Option L) :
    Setoid.ker (update (Quotient.mk π' ∘ some) z (Quotient.mk π' x)) = Setoid.comap (update some z x) π' := by
  rw [← comp_update]
  ext a b
  exact Quotient.eq (r := π')

lemma ker_some (π' : Setoid (Option L)) (z : L) :
    Setoid.ker (update (Quotient.mk π' ∘ some) z (Quotient.mk π' (some z))) = Setoid.comap some π' := by
  rw [ker_update, update_eq_self]

/-- `z` and its copy in one block: the coordinate is the old one. -/
lemma split_join (G : Graph L) (z : L) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : total G ≤ a + b)
    (π' : Setoid (Option L)) (h : π' (some z) none) :
    S (split G z a b ha hb) π' = S G (Setoid.comap some π') := by
  have hq : Quotient.mk π' (some z) = Quotient.mk π' none := Quotient.sound h
  have hπ := ker_mk π'
  apply le_antisymm
  · have h1 := split_le G z a b ha hb (Quotient.mk π') (Quotient.mk π' (some z))
    rw [hπ, ker_some, cutw_self, ← hq, cutw_self] at h1
    linarith
  · obtain ⟨k, hk⟩ := split_ex G z a b ha hb (Quotient.mk π')
    rw [hπ] at hk
    by_cases h1 : k = Quotient.mk π' (some z)
    · rw [h1, ker_some, cutw_self, ← hq, cutw_self] at hk
      linarith
    · rw [cutw_ne h1, cutw_ne (hq ▸ h1)] at hk
      have h2 := S_nonneg G (Setoid.ker (update (Quotient.mk π' ∘ some) z k))
      have h3 := S_le_total G (Setoid.comap some π')
      linarith

/-- `z` and its copy in two blocks, first family. -/
lemma split_sep (G : Graph L) (z : L) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : total G ≤ a)
    (π' : Setoid (Option L)) (h : ¬ π' (some z) none) :
    S (split G z a b ha hb) π' = min (b + S G (Setoid.comap some π'))
      (a + S G (Setoid.comap (update some z none) π')) := by
  have hq : Quotient.mk π' (some z) ≠ Quotient.mk π' none := fun hh => h (Quotient.exact hh)
  have hπ := ker_mk π'
  apply le_antisymm
  · have h1 := split_le G z a b ha hb (Quotient.mk π') (Quotient.mk π' (some z))
    rw [hπ, ker_some, cutw_self, cutw_ne hq] at h1
    have h2 := split_le G z a b ha hb (Quotient.mk π') (Quotient.mk π' none)
    rw [hπ, ker_update, cutw_self, cutw_ne hq.symm] at h2
    exact le_min (by linarith) (by linarith)
  · obtain ⟨k, hk⟩ := split_ex G z a b ha hb (Quotient.mk π')
    rw [hπ] at hk
    by_cases h1 : k = Quotient.mk π' (some z)
    · rw [h1, ker_some, cutw_self, cutw_ne hq] at hk
      exact (min_le_left _ _).trans (by linarith)
    · by_cases h2 : k = Quotient.mk π' none
      · rw [h2, ker_update, cutw_self, cutw_ne hq.symm] at hk
        exact (min_le_right _ _).trans (by linarith)
      · rw [cutw_ne h1, cutw_ne h2] at hk
        have h3 := S_nonneg G (Setoid.ker (update (Quotient.mk π' ∘ some) z k))
        have h4 := S_le_total G (Setoid.comap some π')
        exact (min_le_left _ _).trans (by linarith)

/-- `z` and its copy each alone in a block; the graph has an extra edge of weight `β` between `z` and `o`. -/
lemma split_alone (G : Graph L) (z o : L) (hoz : o ≠ z) (a b β : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hβ : 0 ≤ β)
    (hba : b ≤ a) (hG : total G ≤ β) (π' : Setoid (Option L)) (h : ¬ π' (some z) none)
    (hr : Setoid.comap some π' = Setoid.comap (update some z none) π') :
    S (split (glue G (bell o z β hβ)) z a b ha hb) π' = min (b + β + S G (Setoid.comap some π'))
      (a + b + S G (Setoid.comap (update some z (some o)) π')) := by
  have hq : Quotient.mk π' (some z) ≠ Quotient.mk π' none := fun hh => h (Quotient.exact hh)
  have hπ := ker_mk π'
  have ho : π' (some o) (some z) ↔ π' (some o) none := by
    have h1 : Setoid.comap some π' o z ↔ Setoid.comap (update some z none) π' o z := by rw [hr]
    simpa [Setoid.comap_rel, update_of_ne hoz] using h1
  have ho1 : ¬ π' (some o) (some z) := fun hh => h (π'.trans' (π'.symm' hh) (ho.1 hh))
  have ho2 : ¬ π' (some o) none := fun hh => ho1 (ho.2 hh)
  have hq1 : Quotient.mk π' (some o) ≠ Quotient.mk π' (some z) := fun hh => ho1 (Quotient.exact hh)
  have hq2 : Quotient.mk π' (some o) ≠ Quotient.mk π' none := fun hh => ho2 (Quotient.exact hh)
  have e1 : S (glue G (bell o z β hβ)) (Setoid.comap some π') = S G (Setoid.comap some π') + β := by
    rw [S_glue, S_bell, if_neg (show ¬ Setoid.comap some π' o z from ho1)]
  have e3 : S (glue G (bell o z β hβ)) (Setoid.comap (update some z (some o)) π')
      = S G (Setoid.comap (update some z (some o)) π') := by
    rw [S_glue, S_bell, if_pos (show Setoid.comap (update some z (some o)) π' o z by
      simp only [Setoid.comap_rel, update_of_ne hoz, update_self]; exact π'.refl' _), add_zero]
  apply le_antisymm
  · have h1 := split_le (glue G (bell o z β hβ)) z a b ha hb (Quotient.mk π') (Quotient.mk π' (some z))
    rw [hπ, ker_some, cutw_self, cutw_ne hq, e1] at h1
    have h2 := split_le (glue G (bell o z β hβ)) z a b ha hb (Quotient.mk π') (Quotient.mk π' (some o))
    rw [hπ, ker_update, cutw_ne hq1, cutw_ne hq2, e3] at h2
    exact le_min (by linarith) (by linarith)
  · obtain ⟨k, hk⟩ := split_ex (glue G (bell o z β hβ)) z a b ha hb (Quotient.mk π')
    rw [hπ] at hk
    by_cases h1 : k = Quotient.mk π' (some z)
    · rw [h1, ker_some, cutw_self, cutw_ne hq, e1] at hk
      exact (min_le_left _ _).trans (by linarith)
    · by_cases h2 : k = Quotient.mk π' none
      · rw [h2, ker_update, cutw_self, cutw_ne hq.symm, ← hr, e1] at hk
        exact (min_le_left _ _).trans (by linarith)
      · rw [cutw_ne h1, cutw_ne h2] at hk
        by_cases h3 : k = Quotient.mk π' (some o)
        · rw [h3, ker_update, e3] at hk
          exact (min_le_right _ _).trans (by linarith)
        · have h4 : S (glue G (bell o z β hβ)) (Setoid.ker (update (Quotient.mk π' ∘ some) z k)) =
              S G (Setoid.ker (update (Quotient.mk π' ∘ some) z k)) + β := by
            rw [S_glue, S_bell, if_neg]
            show ¬ (update (Quotient.mk π' ∘ some) z k o = update (Quotient.mk π' ∘ some) z k z)
            rw [update_of_ne hoz, update_self]
            exact fun hh => h3 hh.symm
          rw [h4] at hk
          have h5 := S_nonneg G (Setoid.ker (update (Quotient.mk π' ∘ some) z k))
          have h6 := S_le_total G (Setoid.comap (update some z (some o)) π')
          exact (min_le_right _ _).trans (by linarith)

lemma total_nonneg (G : Graph L) : 0 ≤ total G := sum_nonneg fun e _ => G.w_nonneg e

lemma total_glue_bell (G : Graph L) (o z : L) (β : ℝ) (hβ : 0 ≤ β) : total (glue G (bell o z β hβ)) = total G + β := by
  have h : total (glue G (bell o z β hβ)) = ∑ e : G.E ⊕ Unit, Sum.elim G.w (fun _ => β) e := rfl
  rw [h, Fintype.sum_sum_type]
  simp [total]

end

/-! ### Two elementary lemmas -/

/-- A sum of functions `a_i min(d_i, u)` that is constant in `u` has no change of slope. -/
lemma slope {ι : Type} (s : Finset ι) (a d : ι → ℝ) (M C : ℝ)
    (h : ∀ u, |u| ≤ M → ∑ i ∈ s, a i * min (d i) u = C) (r : ℝ) (hr : |r| < M) :
    ∑ i ∈ s with d i = r, a i = 0 := by
  have hε : ∃ ε > 0, ∀ i ∈ s, d i ≠ r → ε ≤ |d i - r| := by
    clear h
    induction s using Finset.induction with
    | empty => exact ⟨1, one_pos, by simp⟩
    | insert x s hx ih =>
      obtain ⟨ε, h0, h1⟩ := ih
      by_cases hd : d x = r
      · refine ⟨ε, h0, fun i hi hne => ?_⟩
        rcases mem_insert.1 hi with rfl | hi
        · exact absurd hd hne
        · exact h1 i hi hne
      · refine ⟨min ε |d x - r|, lt_min h0 (abs_pos.2 (sub_ne_zero.2 hd)), fun i hi hne => ?_⟩
        rcases mem_insert.1 hi with rfl | hi
        · exact min_le_right _ _
        · exact (min_le_left _ _).trans (h1 i hi hne)
  obtain ⟨ε0, h0, h1⟩ := hε
  obtain ⟨hr1, hr2⟩ := abs_lt.1 hr
  set ε := min ε0 (min (M - r) (M + r)) with hεd
  have e0 : 0 < ε := lt_min h0 (lt_min (by linarith) (by linarith))
  have e1 : ε ≤ ε0 := min_le_left _ _
  have e2 : ε ≤ M - r := (min_le_right _ _).trans (min_le_left _ _)
  have e3 : ε ≤ M + r := (min_le_right _ _).trans (min_le_right _ _)
  have a1 := h (r + ε) (abs_le.2 ⟨by linarith, by linarith⟩)
  have a2 := h (r - ε) (abs_le.2 ⟨by linarith, by linarith⟩)
  have a3 := h r hr.le
  have a4 : ∑ i ∈ s, (a i * min (d i) (r + ε) + a i * min (d i) (r - ε) - 2 * (a i * min (d i) r)) = 0 := by
    rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, a1, a2, a3]; ring
  have a5 : ∀ i ∈ s, a i * min (d i) (r + ε) + a i * min (d i) (r - ε) - 2 * (a i * min (d i) r)
      = if d i = r then -ε * a i else 0 := by
    intro i hi
    split_ifs with hd
    · rw [hd, min_eq_left (by linarith), min_eq_right (by linarith), min_self]; ring
    · have h2 := e1.trans (h1 i hi hd)
      rcases le_total (d i) r with h3 | h3
      · rw [abs_of_nonpos (by linarith)] at h2
        rw [min_eq_left (by linarith), min_eq_left (by linarith), min_eq_left h3]; ring
      · rw [abs_of_nonneg (by linarith)] at h2
        rw [min_eq_right (by linarith), min_eq_right (by linarith), min_eq_right h3]; ring
  rw [sum_congr rfl a5, ← sum_filter, ← mul_sum] at a4
  exact (mul_eq_zero.1 a4).resolve_left (by linarith)

/-- The functional `x_{p₁} - x_{p₂} - x_{p₃} + x_{p₄}`. -/
noncomputable def four (p : Setoid L × Setoid L × Setoid L × Setoid L) : Setoid L → ℝ := fun π =>
  ((if π = p.1 then 1 else 0) - if π = p.2.1 then 1 else 0) - ((if π = p.2.2.1 then 1 else 0) - if π = p.2.2.2 then 1 else 0)

lemma dot_four [Finite L] (p : Setoid L × Setoid L × Setoid L × Setoid L) (x : Setoid L → ℝ) :
    dot (four p) x = (x p.1 - x p.2.1) - (x p.2.2.1 - x p.2.2.2) := by
  unfold dot four
  simp only [sub_mul, sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', mem_univ, if_true]

lemma dot_add_smul [Finite L] [Nonempty L] (e : Setoid L → ℝ) (G H : Graph L) (t : ℝ) (ht : 0 ≤ t) :
    dot e (S (glue G (scale t ht H))) = dot e (S G) + t * dot e (S H) := by
  unfold dot
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun π _ => ?_
  rw [S_glue, S_scale]; ring

/-- There is one tight graph on which no functional of a finite list vanishes, unless it vanishes on all tight graphs. -/
lemma exists_generic [Finite L] [Nonempty L] (e : Setoid L → ℝ) (F : Finset (Setoid L → ℝ))
    (hF : ∀ f ∈ F, ∃ G : Graph L, dot e (S G) = 0 ∧ dot f (S G) ≠ 0) :
    ∃ G : Graph L, dot e (S G) = 0 ∧ ∀ f ∈ F, dot f (S G) ≠ 0 := by
  induction F using Finset.induction with
  | empty =>
    refine ⟨edgeless L, ?_, by simp⟩
    exact sum_eq_zero fun π _ => by rw [S_edgeless, mul_zero]
  | insert f F hf ih =>
    obtain ⟨G1, h1, h1'⟩ := ih fun g hg => hF g (mem_insert_of_mem hg)
    obtain ⟨G2, h2, h2'⟩ := hF f (mem_insert_self _ _)
    obtain ⟨t, ht, htn⟩ := (Set.Ioi_infinite (0 : ℝ)).exists_notMem_finset
      ((insert f F).image fun g => - dot g (S G1) / dot g (S G2))
    have ht0 : (0 : ℝ) < t := ht
    refine ⟨glue G1 (scale t ht0.le G2), by rw [dot_add_smul, h1, h2]; ring, fun g hg h0 => ?_⟩
    rw [dot_add_smul] at h0
    by_cases h3 : dot g (S G2) = 0
    · rcases mem_insert.1 hg with rfl | hg'
      · exact h2' h3
      · rw [h3, mul_zero, add_zero] at h0; exact h1' g hg' h0
    · refine htn (mem_image.2 ⟨g, hg, ?_⟩)
      rw [div_eq_iff h3]; linarith

/-- The generic tight graph of the proof: differences of coordinates coincide only if they coincide as functionals. -/
lemma Good.generic [Finite L] [Nonempty L] {e : Setoid L → ℝ} (he : Good e) :
    ∃ G : Graph L, dot e (S G) = 0 ∧ ∀ p1 p2 p3 p4, S G p1 - S G p2 = S G p3 - S G p4 → p1 ≠ p2 → p1 = p3 ∧ p2 = p4 := by
  obtain ⟨G, hG, h⟩ := exists_generic e
    ((univ.image (four (L := L))).filter fun f => ∃ G : Graph L, dot e (S G) = 0 ∧ dot f (S G) ≠ 0)
    (fun f hf => (mem_filter.1 hf).2)
  refine ⟨G, hG, fun p1 p2 p3 p4 h12 hne => ?_⟩
  have hz : ∀ H : Graph L, dot e (S H) = 0 → dot (four (p1, p2, p3, p4)) (S H) = 0 := by
    intro H hH
    by_contra hh
    refine h _ (mem_filter.2 ⟨mem_image_of_mem _ (mem_univ (p1, p2, p3, p4)), H, hH, hh⟩) ?_
    rw [dot_four]; simp only; linarith
  obtain ⟨c, hc⟩ := he.rigid _ hz
  obtain ⟨s, hs, hs'⟩ := he.five
  have hc0 : c = 0 := by
    by_contra hcn
    have hsub : s ⊆ {p1, p2, p3, p4} := by
      intro π hπ
      by_contra hn
      simp only [mem_insert, mem_singleton, not_or] at hn
      have h1 := hc π (hs' π hπ).1
      simp only [four, if_neg hn.1, if_neg hn.2.1, if_neg hn.2.2.1, if_neg hn.2.2.2, sub_self] at h1
      exact mul_ne_zero hcn (hs' π hπ).2 h1.symm
    have := (card_le_card hsub).trans card_le_four
    omega
  have hv : ∀ π, π ≠ ⊤ → ((if π = p1 then 1 else 0) - (if π = p2 then 1 else 0) : ℝ)
      = (if π = p3 then 1 else 0) - if π = p4 then 1 else 0 := by
    intro π hπ
    have h1 := hc π hπ
    rw [hc0, zero_mul] at h1
    exact sub_eq_zero.1 h1
  have c1 : p1 ≠ ⊤ → p1 = p3 := by
    intro h1; by_contra hh
    have := hv p1 h1
    rw [if_pos rfl, if_neg hne, if_neg hh] at this
    split_ifs at this <;> norm_num at this
  have c2 : p2 ≠ ⊤ → p2 = p4 := by
    intro h1; by_contra hh
    have := hv p2 h1
    rw [if_pos rfl, if_neg hne.symm, if_neg hh] at this
    split_ifs at this <;> norm_num at this
  by_cases h1 : p1 = ⊤
  · have h2 : p2 ≠ ⊤ := fun h => hne (h1.trans h.symm)
    refine ⟨?_, c2 h2⟩
    by_contra hh
    have h3 : p3 ≠ ⊤ := fun h => hh (h1.trans h.symm)
    have := hv p3 h3
    rw [if_neg (Ne.symm hh), if_pos rfl, c2 h2] at this
    split_ifs at this <;> norm_num at this
  · refine ⟨c1 h1, ?_⟩
    by_cases h2 : p2 = ⊤
    · by_contra hh
      have h4 : p4 ≠ ⊤ := fun h => hh (h2.trans h.symm)
      have := hv p4 h4
      rw [if_neg (Ne.symm hh), if_pos rfl, c1 h1] at this
      split_ifs at this <;> norm_num at this
    · exact c2 h2

end QGMe
