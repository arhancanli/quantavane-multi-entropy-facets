import QGMeLift

/-! # The lifting theorem for every grouping of regions, and the facet statements for both cones -/

namespace QGMe
open Finset Module Function
open scoped Classical

variable {L L' L'' K : Type}

/-- The map `Option L → L` that sends the new region `none` to `z`. -/
def old (z : L) : Option L → L := fun o => o.getD z

lemma old_surj (z : L) : Surjective (old z) := fun l => ⟨some l, rfl⟩

lemma comap_old (z : L) (π' : Setoid (Option L)) (h : π' (some z) none) :
    Setoid.comap (old z) (Setoid.comap some π') = π' := by
  have h1 : ∀ a : Option L, π' (some (old z a)) a := by
    rintro (_ | a)
    · exact h
    · exact π'.refl' _
  ext a b
  exact ⟨fun hh => π'.trans' (π'.symm' (h1 a)) (π'.trans' hh (h1 b)),
    fun hh => π'.trans' (h1 a) (π'.trans' hh (π'.symm' (h1 b)))⟩

lemma lift_old_join [Finite L] (z : L) (ψ : Setoid L → ℝ) (π' : Setoid (Option L)) (h : π' (some z) none) :
    lift (old z) ψ π' = ψ (Setoid.comap some π') := by
  conv_lhs => rw [← comap_old z π' h]
  exact lift_comap _ (old_surj z) _ _

lemma lift_old_sep [Finite L] (z : L) (ψ : Setoid L → ℝ) (π' : Setoid (Option L)) (h : ¬ π' (some z) none) :
    lift (old z) ψ π' = 0 :=
  sum_eq_zero fun π _ => if_neg fun hh => h (by rw [← hh]; exact π.refl' z)

/-- The two partitions obtained by moving `z` determine a partition that separates `z` from its copy. -/
lemma determined (z : L) (π1 π2 : Setoid (Option L)) (h1 : ¬ π1 (some z) none) (h2 : ¬ π2 (some z) none)
    (ha : Setoid.comap some π1 = Setoid.comap some π2)
    (hb : Setoid.comap (update some z none) π1 = Setoid.comap (update some z none) π2) : π1 = π2 := by
  have c1 : ∀ i j, π1 (some i) (some j) ↔ π2 (some i) (some j) := fun i j => by
    have : Setoid.comap some π1 i j ↔ Setoid.comap some π2 i j := by rw [ha]
    exact this
  have c2 : ∀ i, π1 (some i) none ↔ π2 (some i) none := fun i => by
    by_cases hi : i = z
    · subst hi; exact iff_of_false h1 h2
    · have : Setoid.comap (update some z none) π1 i z ↔ Setoid.comap (update some z none) π2 i z := by rw [hb]
      simpa [Setoid.comap_rel, update_of_ne hi] using this
  ext a b
  rcases a with _ | a <;> rcases b with _ | b
  · exact iff_of_true (π1.refl' _) (π2.refl' _)
  · exact ⟨fun h => π2.symm' ((c2 b).1 (π1.symm' h)), fun h => π1.symm' ((c2 b).2 (π2.symm' h))⟩
  · exact c2 a
  · exact c1 a b

lemma min_shift (c x1 x2 u : ℝ) : min (c + x1) (c + u + x2) = c + x2 + min (x1 - x2) u := by
  rcases le_total (x1 - x2) u with h | h
  · rw [min_eq_left h, min_eq_left (by linarith)]; ring
  · rw [min_eq_right h, min_eq_right (by linarith)]; ring

theorem rigid_split [Finite L] [Nonempty L] {e : Setoid L → ℝ} (he : Good e) (z : L) (φ : Setoid (Option L) → ℝ)
    (hφ : ∀ G' : Graph (Option L), dot (lift (old z) e) (S G') = 0 → dot φ (S G') = 0) :
    ∃ c : ℝ, ∀ π', π' ≠ ⊤ → φ π' = c * lift (old z) e π' := by
  obtain ⟨G, hG, hgen⟩ := he.generic
  -- every split graph of a tight graph is tight
  have tight : ∀ (H : Graph L) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b), total H ≤ a + b → dot e (S H) = 0 →
      dot φ (S (split H z a b ha hb)) = 0 := by
    intro H a b ha hb hab hH
    apply hφ
    rw [dot_lift, ← hH]
    refine sum_congr rfl fun π _ => ?_
    beta_reduce
    rw [split_join H z a b ha hb hab _ (show Setoid.comap (old z) π (some z) none from π.refl' z)]
    rfl
  have hT := total_nonneg G
  have hb1 : ∀ π, 0 ≤ S G π := S_nonneg G
  have hb2 : ∀ π, S G π ≤ total G := S_le_total G
  set M := total G + 1 with hM
  -- step 1
  have A : ∀ π0 : Setoid (Option L), ¬ π0 (some z) none →
      Setoid.comap some π0 ≠ Setoid.comap (update some z none) π0 → φ π0 = 0 := by
    intro π0 h0 hne
    have hs := slope (univ.filter fun π' : Setoid (Option L) => ¬ π' (some z) none) φ
      (fun π' => S G (Setoid.comap some π') - S G (Setoid.comap (update some z none) π')) M
      (-(∑ π' ∈ univ.filter (fun π' : Setoid (Option L) => ¬ π' (some z) none),
          φ π' * (2 * M + S G (Setoid.comap (update some z none) π'))
        + ∑ π' ∈ univ.filter (fun π' : Setoid (Option L) => ¬ ¬ π' (some z) none), φ π' * S G (Setoid.comap some π')))
      ?_ (S G (Setoid.comap some π0) - S G (Setoid.comap (update some z none) π0)) ?_
    · rw [sum_eq_single_of_mem π0 (by simp [h0])] at hs
      · exact hs
      · intro π' hπ' hn
        exfalso
        simp only [mem_filter, mem_univ, true_and] at hπ'
        obtain ⟨e1, e2⟩ := hgen _ _ _ _ hπ'.2.symm hne
        exact hn (determined z π' π0 hπ'.1 h0 e1.symm e2.symm)
    · intro u hu
      obtain ⟨u1, u2⟩ := abs_le.1 hu
      have t := tight G (2 * M + u) (2 * M) (by linarith) (by linarith) (by linarith) hG
      unfold dot at t
      rw [← sum_filter_add_sum_filter_not univ (fun π' : Setoid (Option L) => ¬ π' (some z) none)] at t
      have s1 : ∑ π' ∈ univ.filter (fun π' : Setoid (Option L) => ¬ π' (some z) none),
            φ π' * S (split G z (2 * M + u) (2 * M) (by linarith) (by linarith)) π'
          = ∑ π' ∈ univ.filter (fun π' : Setoid (Option L) => ¬ π' (some z) none),
              φ π' * (2 * M + S G (Setoid.comap (update some z none) π'))
            + ∑ π' ∈ univ.filter (fun π' : Setoid (Option L) => ¬ π' (some z) none),
              φ π' * min (S G (Setoid.comap some π') - S G (Setoid.comap (update some z none) π')) u := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun π' hπ' => ?_
        rw [split_sep G z _ _ _ _ (by linarith) π' (mem_filter.1 hπ').2, min_shift]; ring
      have s2 : ∑ π' ∈ univ.filter (fun π' : Setoid (Option L) => ¬ ¬ π' (some z) none),
            φ π' * S (split G z (2 * M + u) (2 * M) (by linarith) (by linarith)) π'
          = ∑ π' ∈ univ.filter (fun π' : Setoid (Option L) => ¬ ¬ π' (some z) none), φ π' * S G (Setoid.comap some π') := by
        refine sum_congr rfl fun π' hπ' => ?_
        rw [split_join G z _ _ _ _ (by linarith) π' (not_not.1 (mem_filter.1 hπ').2)]
      rw [s1, s2] at t
      linarith
    · rw [abs_lt]
      constructor <;> linarith [hb1 (Setoid.comap some π0), hb2 (Setoid.comap some π0),
        hb1 (Setoid.comap (update some z none) π0), hb2 (Setoid.comap (update some z none) π0)]
  -- another region
  obtain ⟨o, hoz⟩ : ∃ o : L, o ≠ z := by
    obtain ⟨s, hs, hs'⟩ := he.five
    obtain ⟨π, hπ⟩ := card_pos.1 (by omega : 0 < s.card)
    by_contra hh
    push Not at hh
    exact (hs' π hπ).1 (Setoid.eq_top_iff.2 fun x y => by rw [hh x, hh y])
  -- step 2
  have B : ∀ π0 : Setoid (Option L), ¬ π0 (some z) none →
      Setoid.comap some π0 = Setoid.comap (update some z none) π0 → φ π0 = 0 := by
    intro π0 h0 heq
    have hd : ∀ π' : Setoid (Option L), ¬ π' (some z) none →
        Setoid.comap some π' = Setoid.comap (update some z none) π' →
        Setoid.comap (update some z (some o)) π' ≠ Setoid.comap some π' := by
      intro π' h' hr hh
      have h1 : Setoid.comap (update some z (some o)) π' o z ↔ Setoid.comap some π' o z := by rw [hh]
      have h2 : Setoid.comap some π' o z ↔ Setoid.comap (update some z none) π' o z := by rw [hr]
      simp only [Setoid.comap_rel, update_of_ne hoz, update_self] at h1 h2
      have h3 := h1.1 (π'.refl' _)
      exact h' (π'.trans' (π'.symm' h3) (h2.1 h3))
    have hs := slope (univ.filter fun π' : Setoid (Option L) => ¬ π' (some z) none) φ
      (fun π' => S G (Setoid.comap (update some z (some o)) π') - S G (Setoid.comap some π')) M
      (-(∑ π' ∈ univ.filter (fun π' : Setoid (Option L) => ¬ π' (some z) none),
          φ π' * (4 * M + S G (Setoid.comap some π'))
        + ∑ π' ∈ univ.filter (fun π' : Setoid (Option L) => ¬ ¬ π' (some z) none),
          φ π' * S (glue G (bell o z (3 * M) (by linarith))) (Setoid.comap some π')))
      ?_ (S G (Setoid.comap (update some z (some o)) π0) - S G (Setoid.comap some π0)) ?_
    · rw [sum_eq_single_of_mem π0 (by simp [h0])] at hs
      · exact hs
      · intro π' hπ' hn
        simp only [mem_filter, mem_univ, true_and] at hπ'
        by_cases hr : Setoid.comap some π' = Setoid.comap (update some z none) π'
        · exfalso
          obtain ⟨-, e2⟩ := hgen _ _ _ _ hπ'.2 (hd π' hπ'.1 hr)
          exact hn (determined z π' π0 hπ'.1 h0 e2 (hr ▸ heq ▸ e2))
        · exact A π' hπ'.1 hr
    · intro u hu
      obtain ⟨u1, u2⟩ := abs_le.1 hu
      have hG2 : dot e (S (glue G (bell o z (3 * M) (by linarith)))) = 0 := by
        have h1 : dot e (S (glue G (bell o z (3 * M) (by linarith))))
            = dot e (S (glue G (scale (3 * M) (by linarith) (bell o z 1 zero_le_one)))) := by
          refine sum_congr rfl fun π _ => ?_
          rw [S_glue, S_glue, S_scale, S_bell, S_bell]
          split_ifs <;> ring
        rw [h1, dot_add_smul, hG, he.bal]; ring
      have t := tight (glue G (bell o z (3 * M) (by linarith))) (3 * M - u) (M + u) (by linarith) (by linarith)
        (by rw [total_glue_bell]; linarith) hG2
      unfold dot at t
      rw [← sum_filter_add_sum_filter_not univ (fun π' : Setoid (Option L) => ¬ π' (some z) none)] at t
      have s1 : ∑ π' ∈ univ.filter (fun π' : Setoid (Option L) => ¬ π' (some z) none),
            φ π' * S (split (glue G (bell o z (3 * M) (by linarith))) z (3 * M - u) (M + u) (by linarith) (by linarith)) π'
          = ∑ π' ∈ univ.filter (fun π' : Setoid (Option L) => ¬ π' (some z) none),
              φ π' * (4 * M + S G (Setoid.comap some π'))
            + ∑ π' ∈ univ.filter (fun π' : Setoid (Option L) => ¬ π' (some z) none),
              φ π' * min (S G (Setoid.comap (update some z (some o)) π') - S G (Setoid.comap some π')) u := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun π' hπ' => ?_
        have h' := (mem_filter.1 hπ').2
        by_cases hr : Setoid.comap some π' = Setoid.comap (update some z none) π'
        · rw [split_alone G z o hoz _ _ _ _ _ _ (by linarith) (by linarith) π' h' hr]
          have h1 := min_shift (4 * M) (S G (Setoid.comap (update some z (some o)) π')) (S G (Setoid.comap some π')) u
          have h2 : min (M + u + 3 * M + S G (Setoid.comap some π'))
              (3 * M - u + (M + u) + S G (Setoid.comap (update some z (some o)) π'))
              = min (4 * M + S G (Setoid.comap (update some z (some o)) π')) (4 * M + u + S G (Setoid.comap some π')) := by
            rw [min_comm]; congr 1 <;> ring
          rw [h2, h1]; ring
        · rw [A π' h' hr]; ring
      have s2 : ∑ π' ∈ univ.filter (fun π' : Setoid (Option L) => ¬ ¬ π' (some z) none),
            φ π' * S (split (glue G (bell o z (3 * M) (by linarith))) z (3 * M - u) (M + u) (by linarith) (by linarith)) π'
          = ∑ π' ∈ univ.filter (fun π' : Setoid (Option L) => ¬ ¬ π' (some z) none),
            φ π' * S (glue G (bell o z (3 * M) (by linarith))) (Setoid.comap some π') := by
        refine sum_congr rfl fun π' hπ' => ?_
        rw [split_join _ z _ _ _ _ (by rw [total_glue_bell]; linarith) π' (not_not.1 (mem_filter.1 hπ').2)]
      rw [s1, s2] at t
      linarith
    · rw [abs_lt]
      constructor <;> linarith [hb1 (Setoid.comap some π0), hb2 (Setoid.comap some π0),
        hb1 (Setoid.comap (update some z (some o)) π0), hb2 (Setoid.comap (update some z (some o)) π0)]
  -- step 3
  have hz : ∀ π' : Setoid (Option L), ¬ π' (some z) none → φ π' = 0 := fun π' h => by
    by_cases hr : Setoid.comap some π' = Setoid.comap (update some z none) π'
    · exact B π' h hr
    · exact A π' h hr
  have hl : φ = lift (old z) (fun π => φ (Setoid.comap (old z) π)) := by
    funext π'
    by_cases h : π' (some z) none
    · rw [lift_old_join z _ π' h, comap_old z π' h]
    · rw [lift_old_sep z _ π' h, hz π' h]
  obtain ⟨c, hc⟩ := he.rigid (fun π => φ (Setoid.comap (old z) π)) (by
    intro H hH
    have h1 := tight H (total H) (total H) (total_nonneg H) (total_nonneg H) (by linarith [total_nonneg H]) hH
    rw [hl, dot_lift] at h1
    rw [← h1]
    refine sum_congr rfl fun π _ => ?_
    beta_reduce
    rw [split_join H z _ _ _ _ (by linarith [total_nonneg H]) _ (show Setoid.comap (old z) π (some z) none from π.refl' z)]
    rfl)
  refine ⟨c, fun π' hπ' => ?_⟩
  by_cases h : π' (some z) none
  · have hne : Setoid.comap some π' ≠ ⊤ := fun hh => hπ' (by
      rw [← comap_old z π' h, hh]; ext; exact Iff.rfl)
    rw [lift_old_join z e π' h, ← hc _ hne, comap_old z π' h]
  · rw [hz π' h, lift_old_sep z e π' h, mul_zero]

/-- Everything except rigidity is preserved by every lift. -/
lemma Good.lift_of_rigid [Finite L] [Nonempty L] [Finite L'] [Nonempty L'] {e : Setoid L → ℝ} (he : Good e)
    (p : L' → L) (hp : Surjective p)
    (hr : ∀ φ : Setoid L' → ℝ, (∀ G : Graph L', dot (lift p e) (S G) = 0 → dot φ (S G) = 0) →
      ∃ c : ℝ, ∀ π, π ≠ ⊤ → φ π = c * lift p e π) : Good (lift p e) where
  valid G := by rw [dot_lift_S]; exact he.valid _
  pos := by
    obtain ⟨G, hG⟩ := he.pos
    obtain ⟨s, hs⟩ := hp.hasRightInverse
    refine ⟨merge s G, ?_⟩
    rw [dot_lift_S]
    refine lt_of_lt_of_eq hG (sum_congr rfl fun π _ => ?_)
    rw [S_merge, S_merge, ← Setoid.comap_comp, hs.comp_eq_id, Setoid.comap_id]
  rigid := hr
  bal i j := by
    rw [dot_lift_S, ← he.bal (p i) (p j)]
    refine sum_congr rfl fun π _ => ?_
    rw [S_merge, S_bell, S_bell]
    rfl
  five := by
    obtain ⟨s, hs, hs'⟩ := he.five
    refine ⟨s.image (Setoid.comap p), by rwa [card_image_of_injective _ (Setoid.comap_injective p hp)], fun π' hπ' => ?_⟩
    obtain ⟨π, hπ, rfl⟩ := mem_image.1 hπ'
    refine ⟨fun h => (hs' π hπ).1 (Setoid.comap_injective p hp (h.trans ?_)), by rw [lift_comap p hp]; exact (hs' π hπ).2⟩
    ext; exact Iff.rfl

/-- **Splitting one region** of a shared facet gives a shared facet. -/
theorem Good.split [Finite L] [Nonempty L] {e : Setoid L → ℝ} (he : Good e) (z : L) : Good (lift (old z) e) :=
  he.lift_of_rigid _ (old_surj z) fun φ hφ => rigid_split he z φ hφ

lemma Good.relabel [Finite L] [Nonempty L] [Finite L'] [Nonempty L'] {e : Setoid L → ℝ} (he : Good e) (σ : L' ≃ L) :
    Good (lift σ e) := by
  refine he.lift_of_rigid _ σ.surjective fun φ hφ => ?_
  have hs : ∀ π' : Setoid L', Setoid.comap σ (Setoid.comap σ.symm π') = π' := fun π' => by
    rw [← Setoid.comap_comp, σ.symm_comp_self, Setoid.comap_id]
  have hs' : ∀ π : Setoid L, Setoid.comap σ.symm (Setoid.comap σ π) = π := fun π => by
    rw [← Setoid.comap_comp, σ.self_comp_symm, Setoid.comap_id]
  have hl : ∀ ψ : Setoid L → ℝ, ∀ π', lift σ ψ π' = ψ (Setoid.comap σ.symm π') := fun ψ π' => by
    conv_lhs => rw [← hs π']
    exact lift_comap _ σ.surjective _ _
  have hφl : φ = lift σ (fun π => φ (Setoid.comap σ π)) := by
    funext π'; rw [hl, hs]
  have hS : ∀ (G : Graph L) π, S (merge σ (merge σ.symm G)) π = S G π := fun G π => by
    rw [S_merge, S_merge, hs']
  obtain ⟨c, hc⟩ := he.rigid (fun π => φ (Setoid.comap σ π)) (by
    intro G hG
    have h1 := hφ (merge σ.symm G) (by
      rw [dot_lift_S, ← hG]; exact sum_congr rfl fun π _ => by rw [hS])
    rw [hφl, dot_lift_S] at h1
    rw [← h1]; exact sum_congr rfl fun π _ => by rw [hS])
  refine ⟨c, fun π' hπ' => ?_⟩
  rw [hl, ← hc _ (fun h => hπ' (by rw [← hs π', h]; ext; exact Iff.rfl)), hs]

/-- **Lifting theorem.** Every grouping `p` of a finite set `L'` of regions into the regions `L`. -/
theorem Good.lift_all : ∀ (n : ℕ) (L' : Type) [Finite L'] [Nonempty L'], Nat.card L' = n → ∀ (L : Type) [Finite L] [Nonempty L]
    (e : Setoid L → ℝ) (p : L' → L), Surjective p → Good e → Good (lift p e) := by
  intro n
  induction n with
  | zero => intro L' _ _ hn; exact absurd hn Nat.card_pos.ne'
  | succ n ih =>
    intro L' _ _ hn L _ _ e p hp he
    by_cases hinj : Injective p
    · exact he.relabel (Equiv.ofBijective p ⟨hinj, hp⟩)
    · obtain ⟨x, y, hxy, hne⟩ : ∃ x y, p x = p y ∧ x ≠ y := by
        by_contra hh; push Not at hh; exact hinj fun x y h => hh x y h
      let σ : L' ≃ Option {i : L' // i ≠ x} := (Equiv.optionSubtypeNe x).symm
      let y' : {i : L' // i ≠ x} := ⟨y, hne.symm⟩
      let p' : {i : L' // i ≠ x} → L := fun i => p i.1
      have : Nonempty {i : L' // i ≠ x} := ⟨y'⟩
      have hp' : Surjective p' := fun l => by
        obtain ⟨i, hi⟩ := hp l
        by_cases h : i = x
        · exact ⟨y', by rw [← hi, h, hxy]⟩
        · exact ⟨⟨i, h⟩, hi⟩
      have hcard : Nat.card {i : L' // i ≠ x} = n := by
        have h1 := Nat.card_congr σ
        rw [hn, Finite.card_option] at h1
        omega
      have h1 := ((ih {i : L' // i ≠ x} hcard L e p' hp' he).split y').relabel σ
      rw [lift_lift, lift_lift] at h1
      have h2 : p' ∘ old y' ∘ σ = p := by
        funext i
        by_cases h : i = x
        · subst h
          simp [σ, old, p', y', hxy]
        · simp [σ, old, p', h]
      rw [← h2]; exact h1

/-! ### From `Good` to facets of the two cones -/

lemma facet_sub [Finite L] [Nonempty L] {e : Setoid L → ℝ} (he : Good e) (p : Setoid L → Prop)
    (hp : ∀ π, p π → π ≠ ⊤) (h0 : ∀ (G : Graph L) π, ¬ p π → e π * S G π = 0) :
    IsFacet (coneOn p) (fun π => e π.1) ∧
    Submodule.span ℝ {x ∈ coneOn p | pair (fun π => e π.1) x = 0} = LinearMap.ker (pair fun π => e π.1) ∧
    Submodule.span ℝ (coneOn p) = ⊤ := by
  have h1 : ∀ (G : Graph L) (x : {π // p π} → ℝ), (∀ π, x π = S G π.1) → pair (fun π => e π.1) x = dot e (S G) := by
    intro G x hx
    rw [pair_apply]; simp only [hx]
    exact sum_sub p (fun π => e π * S G π) (h0 G)
  refine facet_of_rigid _ _ ?_ ?_ ?_
  · rintro x ⟨G, hx⟩; rw [h1 G x hx]; exact he.valid G
  · obtain ⟨G, hG⟩ := he.pos
    exact ⟨fun π => S G π.1, ⟨G, fun _ => rfl⟩, by rw [h1 G _ fun _ => rfl]; exact hG⟩
  · intro φ hφ
    obtain ⟨c, hc⟩ := he.rigid (fun π => if h : p π then φ ⟨π, h⟩ else 0) (by
      intro G hG
      refine Eq.trans ?_ (hφ (fun π => S G π.1) ⟨G, fun _ => rfl⟩ (by rw [h1 G _ fun _ => rfl]; exact hG))
      unfold dot
      rw [← sum_sub p (fun π => (if h : p π then φ ⟨π, h⟩ else 0) * S G π) (fun π h => by simp only [dif_neg h, zero_mul]), pair_apply]
      exact sum_congr rfl fun π _ => by simp only [dif_pos π.2])
    exact ⟨c, fun π => by have := hc π.1 (hp _ π.2); simpa only [dif_pos π.2] using this⟩

/-- `e` involves entropies only: coordinates with exactly two blocks. -/
def Entropic (e : Setoid L → ℝ) : Prop := ∀ π, e π ≠ 0 → TwoBlocks π

lemma TwoBlocks.ne_top {π : Setoid L} (h : TwoBlocks π) : π ≠ ⊤ := by
  rintro rfl; obtain ⟨i, j, h, -⟩ := h; exact h trivial

lemma Entropic.lift [Finite L] {e : Setoid L → ℝ} (h : Entropic e) (p : L' → L) (hp : Surjective p) :
    Entropic (QGMe.lift p e) := by
  intro π' hπ'
  obtain ⟨π, -, hπ⟩ := exists_ne_zero_of_sum_ne_zero hπ'
  by_cases hh : Setoid.comap p π = π'
  · rw [if_pos hh] at hπ
    obtain ⟨i, j, h1, h2⟩ := h π hπ
    obtain ⟨i', rfl⟩ := hp i
    obtain ⟨j', rfl⟩ := hp j
    rw [← hh]
    exact ⟨i', j', h1, fun k => h2 (p k)⟩
  · rw [if_neg hh] at hπ; exact absurd rfl hπ

/-- A good functional is a facet of the multi-entropy cone; the face spans the whole hyperplane, so no relation holds on it
beyond the inequality itself. -/
theorem Good.facet_multi [Finite L] [Nonempty L] {e : Setoid L → ℝ} (he : Good e) :
    IsFacet (multiEntropyCone L) (fun π => e π.1) ∧
    Submodule.span ℝ {x ∈ multiEntropyCone L | pair (fun π => e π.1) x = 0} = LinearMap.ker (pair fun π => e π.1) ∧
    Submodule.span ℝ (multiEntropyCone L) = ⊤ :=
  facet_sub he _ (fun _ h => h) fun G π h => by rw [not_not.1 h, S_top, mul_zero]

/-- A good functional on entropies is a facet of the entropy cone. -/
theorem Good.facet_entropy [Finite L] [Nonempty L] {e : Setoid L → ℝ} (he : Good e) (h2 : Entropic e) :
    IsFacet (entropyCone L) (fun π => e π.1) :=
  (facet_sub he _ (fun _ h => h.ne_top) fun G π h => by
    rw [show e π = 0 from by_contra fun hh => h (h2 π hh), zero_mul]).1

end QGMe
