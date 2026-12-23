import QGMeLiftAll
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-! # Contraction maps; subadditivity and monogamy are not facets of the multi-entropy cone -/

namespace QGMe
open Finset Module Function

variable {L L' K K' : Type}

lemma cutw_mul (x y : K) (w : ℝ) : cutw x y w = w * cutw x y 1 := by
  unfold cutw; split_ifs <;> simp

lemma cutw_tri (x y z : K) : cutw x z 1 ≤ cutw x y 1 + cutw y z 1 := by
  classical
  unfold cutw
  by_cases h1 : x = y <;> by_cases h2 : y = z <;> by_cases h3 : x = z <;> simp_all

lemma cutw_nat [DecidableEq K] (x y : K) : cutw x y 1 = ((if x = y then 0 else 1 : ℕ) : ℝ) := by
  unfold cutw; split_ifs <;> simp

/-- **Contraction maps prove inequalities.** `g l` and `g' r` are the partitions on the larger and on the smaller side, with
integer coefficients `α`, `β`. `f` maps the cells of the left cuts to the cells of the right cuts, has the right values at the regions,
and a change of one left coordinate `a` costs at most `α a` on the right. -/
theorem contraction [Finite L] [Nonempty L] {Λ R : Type} [Fintype Λ] [DecidableEq Λ] [Fintype R] [DecidableEq K']
    (g : Λ → L → K) (g' : R → L → K') (α : Λ → ℕ) (β : R → ℕ) (f : (Λ → K) → R → K')
    (hb : ∀ i r, f (fun l => g l i) r = g' r i)
    (hc : ∀ (x : Λ → K) (a : Λ) (k : K), ∑ r, β r * (if f x r = f (update x a k) r then 0 else 1) ≤ α a) (G : Graph L) :
    ∑ r, (β r : ℝ) * S G (Setoid.ker (g' r)) ≤ ∑ l, (α l : ℝ) * S G (Setoid.ker (g l)) := by
  have h1 : ∀ (s : Finset Λ) (x y : Λ → K), (∀ l, l ∉ s → x l = y l) →
      ∑ r, (β r : ℝ) * cutw (f x r) (f y r) 1 ≤ ∑ l ∈ s, (α l : ℝ) * cutw (x l) (y l) 1 := by
    intro s
    induction s using Finset.induction with
    | empty =>
      intro x y h
      have : x = y := funext fun l => h l (by simp)
      simp [this, cutw_self]
    | insert a s ha ih =>
      intro x y h
      by_cases hxy : x a = y a
      · refine (ih x y fun l hl => ?_).trans ?_
        · by_cases hla : l = a
          · rw [hla, hxy]
          · exact h l (by simp [hla, hl])
        · rw [sum_insert ha, hxy, cutw_self, mul_zero, zero_add]
      · have h2 := ih (update x a (y a)) y (fun l hl => by
          by_cases hla : l = a
          · subst hla; simp
          · rw [update_of_ne hla]; exact h l (by simp [hla, hl]))
        have h3 : ∑ r, (β r : ℝ) * cutw (f x r) (f (update x a (y a)) r) 1 ≤ α a := by
          have := hc x a (y a)
          simp only [cutw_nat]
          exact_mod_cast this
        have h4 : ∑ l ∈ s, (α l : ℝ) * cutw (update x a (y a) l) (y l) 1 = ∑ l ∈ s, (α l : ℝ) * cutw (x l) (y l) 1 :=
          sum_congr rfl fun l hl => by rw [update_of_ne (show l ≠ a from fun h => ha (h ▸ hl))]
        rw [sum_insert ha, cutw_ne hxy, mul_one, ← h4]
        refine le_trans ?_ (add_le_add h3 h2)
        rw [← sum_add_distrib]
        refine sum_le_sum fun r _ => ?_
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (cutw_tri _ _ _) (Nat.cast_nonneg _)
  choose c hcc using fun l => S_ex G (g l)
  have h2 : ∀ (r : R) (v : L ⊕ G.I), Sum.elim (g' r) (fun i => f (fun l => c l i) r) v
      = f (fun l => Sum.elim (g l) (c l) v) r := by
    rintro r (i | i)
    · exact (hb i r).symm
    · rfl
  have h3 : ∀ r, S G (Setoid.ker (g' r)) ≤ ∑ e, G.w e * cutw (f (fun l => Sum.elim (g l) (c l) (G.src e)) r)
      (f (fun l => Sum.elim (g l) (c l) (G.tgt e)) r) 1 := by
    intro r
    refine (S_le G (g' r) fun i => f (fun l => c l i) r).trans (le_of_eq ?_)
    refine sum_congr rfl fun e _ => ?_
    rw [h2, h2, cutw_mul]
  calc ∑ r, (β r : ℝ) * S G (Setoid.ker (g' r))
      ≤ ∑ r, (β r : ℝ) * ∑ e, G.w e * cutw (f (fun l => Sum.elim (g l) (c l) (G.src e)) r)
          (f (fun l => Sum.elim (g l) (c l) (G.tgt e)) r) 1 :=
        sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (h3 r) (Nat.cast_nonneg _)
    _ = ∑ e, G.w e * ∑ r, (β r : ℝ) * cutw (f (fun l => Sum.elim (g l) (c l) (G.src e)) r)
          (f (fun l => Sum.elim (g l) (c l) (G.tgt e)) r) 1 := by
        simp only [mul_sum]; rw [sum_comm]
        exact sum_congr rfl fun e _ => sum_congr rfl fun r _ => by ring
    _ ≤ ∑ e, G.w e * ∑ l, (α l : ℝ) * cutw (Sum.elim (g l) (c l) (G.src e)) (Sum.elim (g l) (c l) (G.tgt e)) 1 :=
        sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (h1 univ _ _ (by simp)) (G.w_nonneg e)
    _ = ∑ l, (α l : ℝ) * S G (Setoid.ker (g l)) := by
        simp only [mul_sum]; rw [sum_comm]
        refine sum_congr rfl fun l _ => ?_
        rw [← hcc l, cost, mul_sum]
        refine sum_congr rfl fun e _ => ?_
        rw [cutw_mul _ _ (G.w e)]; ring

/-! ### Small graphs with integer weights -/

/-- Two internal vertices `false`, `true`, joined to region `l` by edges of weights `a l`, `b l`, and to each other by an edge of weight `t`. -/
def tree [Fintype L] (a b : L → ℕ) (t : ℕ) : Graph L where
  I := Bool
  E := L ⊕ L ⊕ Unit
  src := Sum.elim (fun _ => Sum.inr false) (Sum.elim (fun _ => Sum.inr true) (fun _ => Sum.inr false))
  tgt := Sum.elim (fun l => Sum.inl l) (Sum.elim (fun l => Sum.inl l) (fun _ => Sum.inr true))
  w := Sum.elim (fun l => (a l : ℝ)) (Sum.elim (fun l => (b l : ℝ)) (fun _ => (t : ℝ)))
  w_nonneg := by rintro (l | l | l) <;> exact Nat.cast_nonneg _

/-- Cost of putting the first internal vertex to the block of region `x` and the second to the block of region `y`. -/
def costT [Fintype L] [DecidableEq K] (a b : L → ℕ) (t : ℕ) (f : L → K) (x y : L) : ℕ :=
  ∑ l, a l * (if f x = f l then 0 else 1) + ∑ l, b l * (if f y = f l then 0 else 1) + t * (if f x = f y then 0 else 1)

lemma cost_tree [Fintype L] [DecidableEq K] (a b : L → ℕ) (t : ℕ) (f : L → K) (c : Bool → K) (x y : L)
    (hx : c false = f x) (hy : c true = f y) : cost (tree a b t) f c = costT a b t f x y := by
  have h : cost (tree a b t) f c = ∑ e : L ⊕ L ⊕ Unit,
      cutw (Sum.elim f c (Sum.elim (fun _ => Sum.inr false) (Sum.elim (fun _ => Sum.inr true) (fun _ => Sum.inr false)) e))
        (Sum.elim f c (Sum.elim (fun l => Sum.inl l) (Sum.elim (fun l => Sum.inl l) (fun _ => Sum.inr true)) e))
        (Sum.elim (fun l => (a l : ℝ)) (Sum.elim (fun l => (b l : ℝ)) (fun _ => (t : ℝ))) e) := rfl
  rw [h, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, hx, hy, Fintype.sum_unique]
  unfold costT
  push_cast
  rw [add_assoc]
  congr 1
  · exact sum_congr rfl fun l _ => by rw [cutw_mul, cutw_nat]; push_cast; rfl
  · congr 1
    · exact sum_congr rfl fun l _ => by rw [cutw_mul, cutw_nat]; push_cast; rfl
    · rw [cutw_mul, cutw_nat]; push_cast; rfl

/-- The multiway cut of such a graph by finite enumeration. -/
theorem S_tree [Fintype L] [Nonempty L] [DecidableEq K] (a b : L → ℕ) (t : ℕ) (f : L → K) (v : ℕ)
    (h1 : ∀ x y, v ≤ costT a b t f x y) (h2 : ∃ x y, costT a b t f x y = v) :
    S (tree a b t) (Setoid.ker f) = v := by
  apply le_antisymm
  · obtain ⟨x, y, h⟩ := h2
    rw [← h, ← cost_tree a b t f (fun i => cond i (f y) (f x)) x y rfl rfl]
    exact S_le _ f _
  · obtain ⟨c, hc⟩ := S_ex (tree a b t) (Quotient.mk (Setoid.ker f))
    rw [ker_mk] at hc
    obtain ⟨x, hx⟩ := Quotient.exists_rep (c false)
    obtain ⟨y, hy⟩ := Quotient.exists_rep (c true)
    rw [← hc]
    have h3 := cost_tree a b t f (fun i => Setoid.kerLift f (c i)) x y
      (by rw [← hx]; rfl) (by rw [← hy]; rfl)
    have h4 : cost (tree a b t) f (fun i => Setoid.kerLift f (c i)) = cost (tree a b t) (Quotient.mk (Setoid.ker f)) c := by
      have hv : ∀ v : L ⊕ Bool, Sum.elim f (fun i => Setoid.kerLift f (c i)) v
          = Setoid.kerLift f (Sum.elim (Quotient.mk _) c v) := by rintro (l | i) <;> rfl
      refine sum_congr rfl fun e _ => ?_
      exact (congrArg₂ (fun p q => cutw p q ((tree a b t).w e)) (hv _) (hv _)).trans
        (cutw_inj (Setoid.kerLift_injective f) _ _ _)
    refine le_trans ?_ (le_of_eq (h3.symm.trans h4))
    exact_mod_cast h1 x y

/-! ### Subadditivity and monogamy -/

open scoped Classical in
/-- The coordinate functional `x_ρ`. -/
noncomputable def co (ρ : Setoid L) : Setoid L → ℝ := fun π => if π = ρ then 1 else 0

lemma dot_co [Finite L] (ρ : Setoid L) (x : Setoid L → ℝ) : dot (co ρ) x = x ρ := by
  classical
  unfold dot co; simp

lemma dot_add [Finite L] (e e' x : Setoid L → ℝ) : dot (e + e') x = dot e x + dot e' x := by
  simp [dot, add_mul, sum_add_distrib]
lemma dot_sub [Finite L] (e e' x : Setoid L → ℝ) : dot (e - e') x = dot e x - dot e' x := by
  simp [dot, sub_mul, sum_sub_distrib]

/-- The partition given by the names of the blocks: `bl ![0,1,2,0]` is `AD:B:C`. -/
abbrev bl {n : ℕ} (f : Fin n → ℕ) : Setoid (Fin n) := Setoid.ker f

/-- `S(A) + S(B) - S(C)` for three regions. -/
noncomputable def SA : Setoid (Fin 3) → ℝ := co (bl ![0,1,1]) + co (bl ![1,0,1]) - co (bl ![1,1,0])
/-- `P = S(A) + S(B) - S(A:B:C)`. -/
noncomputable def P3 : Setoid (Fin 3) → ℝ := co (bl ![0,1,1]) + co (bl ![1,0,1]) - co (bl ![0,1,2])
/-- `Q = 2 S(A:B:C) - S(A) - S(B) - S(C)`. -/
noncomputable def Q3 : Setoid (Fin 3) → ℝ :=
  co (bl ![0,1,2]) + co (bl ![0,1,2]) - co (bl ![0,1,1]) - co (bl ![1,0,1]) - co (bl ![1,1,0])
/-- Monogamy: `S(AB) + S(AC) + S(AD) - S(A) - S(B) - S(C) - S(D)` for four regions. -/
noncomputable def MMI : Setoid (Fin 4) → ℝ :=
  co (bl ![0,0,1,1]) + co (bl ![0,1,0,1]) + co (bl ![0,1,1,0]) - co (bl ![0,1,1,1]) - co (bl ![1,0,1,1])
    - co (bl ![1,1,0,1]) - co (bl ![1,1,1,0])
/-- `F_{4.1} = S(A:B:C:D) + S(AD) - S(AD:B:C) - S(A:BC:D)`. -/
noncomputable def F41 : Setoid (Fin 4) → ℝ :=
  co (bl ![0,1,2,3]) + co (bl ![0,1,1,0]) - co (bl ![0,1,2,0]) - co (bl ![0,1,1,2])
/-- `F_{4.3} = -S(A:B:C:D) + S(AD:B:C) + S(A:BC:D) + S(AB) + S(AC) - S(A) - S(B) - S(C) - S(D)`. -/
noncomputable def F43 : Setoid (Fin 4) → ℝ :=
  co (bl ![0,1,2,0]) + co (bl ![0,1,1,2]) + co (bl ![0,0,1,1]) + co (bl ![0,1,0,1]) - co (bl ![0,1,2,3])
    - co (bl ![0,1,1,1]) - co (bl ![1,0,1,1]) - co (bl ![1,1,0,1]) - co (bl ![1,1,1,0])

theorem P3_valid (G : Graph (Fin 3)) : 0 ≤ dot P3 (S G) := by
  have h := contraction (Λ := Fin 2) (R := Fin 1) (![![0,1,1], ![1,0,1]] : Fin 2 → Fin 3 → Fin 2) ![![0,1,2]] ![1,1] ![1]
    (fun x _ => if x 0 = 0 then 0 else if x 1 = 0 then 1 else (2 : ℕ)) (by decide) (by decide) G
  have e1 : Setoid.ker ((![![0,1,1], ![1,0,1]] : Fin 2 → Fin 3 → Fin 2) 0) = bl ![0,1,1] := by
    ext a b; revert a b; simp only [Setoid.ker_def]; decide
  have e2 : Setoid.ker ((![![0,1,1], ![1,0,1]] : Fin 2 → Fin 3 → Fin 2) 1) = bl ![1,0,1] := by
    ext a b; revert a b; simp only [Setoid.ker_def]; decide
  rw [Fin.sum_univ_two, Fin.sum_univ_one, e1, e2] at h
  simp only [P3, dot_add, dot_sub, dot_co]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_one, one_mul] at h
  linarith

theorem Q3_valid (G : Graph (Fin 3)) : 0 ≤ dot Q3 (S G) := by
  have h := contraction (Λ := Fin 1) (R := Fin 3) (![![0,1,2]] : Fin 1 → Fin 3 → Fin 3) ![![0,1,1], ![1,0,1], ![1,1,0]] ![2] ![1,1,1]
    (fun x r => if x 0 = r then (0 : ℕ) else 1) (by decide) (by decide) G
  have e1 : Setoid.ker ((![![0,1,2]] : Fin 1 → Fin 3 → Fin 3) 0) = bl ![0,1,2] := by
    ext a b; revert a b; simp only [Setoid.ker_def]; decide
  rw [Fin.sum_univ_three, Fin.sum_univ_one, e1] at h
  simp only [Q3, dot_add, dot_sub, dot_co]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Nat.cast_one, one_mul, Nat.cast_ofNat] at h
  simp only [bl] at h ⊢
  linarith

/-- The map for `F_{4.3}` on the `36` cells. Bits 0-1: the block of `A:B:C:D`; bits 2-5: inside the cut of `A`, `B`, `C`, `D`. -/
def tab43 : List ℕ := [3, 0, 0, 4, 3, 2, 1, 0, 35, 3, 3, 0, 0, 0, 8, 0, 1, 2, 9, 1, 3, 3, 11, 3, 0, 16, 0, 0, 2, 18, 1, 2, 3, 19, 3, 3]

/-- Number of a cell. -/
def cell43 (a b c d : Fin 3) : ℕ := 12 * a + 4 * b + (if c = 0 then 0 else 2) + (if d = 0 then 0 else 1)

/-- The map for `F_{4.3}`. -/
def map43 (x : Fin 4 → Fin 3) (r : Fin 5) : ℕ :=
  let v := tab43.getD (cell43 (x 0) (x 1) (x 2) (x 3)) 0
  if r = 0 then v % 4 else v / 2 ^ (r.1 + 1) % 2

/-- Number of cuts that change between two cells. -/
def dist43 (a b c d a' b' c' d' : Fin 3) : ℕ :=
  let v := tab43.getD (cell43 a b c d) 0
  let v' := tab43.getD (cell43 a' b' c' d') 0
  (if v % 4 = v' % 4 then 0 else 1) + (if v / 4 % 2 = v' / 4 % 2 then 0 else 1) + (if v / 8 % 2 = v' / 8 % 2 then 0 else 1)
    + (if v / 16 % 2 = v' / 16 % 2 then 0 else 1) + (if v / 32 % 2 = v' / 32 % 2 then 0 else 1)

lemma map43_ok : ∀ a b c d k : Fin 3, dist43 a b c d k b c d ≤ 1 ∧ dist43 a b c d a k c d ≤ 1 ∧
    dist43 a b c d a b k d ≤ 1 ∧ dist43 a b c d a b c k ≤ 1 := by decide +kernel

theorem F43_valid (G : Graph (Fin 4)) : 0 ≤ dot F43 (S G) := by
  have h := contraction (Λ := Fin 4) (R := Fin 5)
    (![![0,1,2,0], ![0,1,1,2], ![1,1,0,0], ![1,0,1,0]] : Fin 4 → Fin 4 → Fin 3)
    (![![0,1,2,3], ![1,0,0,0], ![0,1,0,0], ![0,0,1,0], ![0,0,0,1]] : Fin 5 → Fin 4 → ℕ) ![1,1,1,1] ![1,1,1,1,1] map43
    (by decide +kernel) (by
      intro x a k
      have hk := map43_ok (x 0) (x 1) (x 2) (x 3) k
      have hs : ∀ y : Fin 4 → Fin 3, ∑ r, (![1,1,1,1,1] : Fin 5 → ℕ) r * (if map43 x r = map43 y r then 0 else 1)
          = dist43 (x 0) (x 1) (x 2) (x 3) (y 0) (y 1) (y 2) (y 3) := by
        intro y
        simp [Fin.sum_univ_succ, map43, dist43]
        ring
      rw [hs]
      fin_cases a
      · simpa [update] using hk.1
      · simpa [update] using hk.2.1
      · simpa [update] using hk.2.2.1
      · simpa [update] using hk.2.2.2) G
  have e1 : Setoid.ker ((![![0,1,2,0], ![0,1,1,2], ![1,1,0,0], ![1,0,1,0]] : Fin 4 → Fin 4 → Fin 3) 0) = bl ![0,1,2,0] := by
    ext a b; revert a b; simp only [Setoid.ker_def]; decide
  have e2 : Setoid.ker ((![![0,1,2,0], ![0,1,1,2], ![1,1,0,0], ![1,0,1,0]] : Fin 4 → Fin 4 → Fin 3) 1) = bl ![0,1,1,2] := by
    ext a b; revert a b; simp only [Setoid.ker_def]; decide
  have e3 : Setoid.ker ((![![0,1,2,0], ![0,1,1,2], ![1,1,0,0], ![1,0,1,0]] : Fin 4 → Fin 4 → Fin 3) 2) = bl ![0,0,1,1] := by
    ext a b; revert a b; simp only [Setoid.ker_def]; decide
  have e4 : Setoid.ker ((![![0,1,2,0], ![0,1,1,2], ![1,1,0,0], ![1,0,1,0]] : Fin 4 → Fin 4 → Fin 3) 3) = bl ![0,1,0,1] := by
    ext a b; revert a b; simp only [Setoid.ker_def]; decide
  have d1 : Setoid.ker ((![![0,1,2,3], ![1,0,0,0], ![0,1,0,0], ![0,0,1,0], ![0,0,0,1]] : Fin 5 → Fin 4 → ℕ) 1) = bl ![0,1,1,1] := by
    ext a b; revert a b; simp only [Setoid.ker_def]; decide
  have d2 : Setoid.ker ((![![0,1,2,3], ![1,0,0,0], ![0,1,0,0], ![0,0,1,0], ![0,0,0,1]] : Fin 5 → Fin 4 → ℕ) 2) = bl ![1,0,1,1] := by
    ext a b; revert a b; simp only [Setoid.ker_def]; decide
  have d3 : Setoid.ker ((![![0,1,2,3], ![1,0,0,0], ![0,1,0,0], ![0,0,1,0], ![0,0,0,1]] : Fin 5 → Fin 4 → ℕ) 3) = bl ![1,1,0,1] := by
    ext a b; revert a b; simp only [Setoid.ker_def]; decide
  have d4 : Setoid.ker ((![![0,1,2,3], ![1,0,0,0], ![0,1,0,0], ![0,0,1,0], ![0,0,0,1]] : Fin 5 → Fin 4 → ℕ) 4) = bl ![1,1,1,0] := by
    ext a b; revert a b; simp only [Setoid.ker_def]; decide
  rw [Fin.sum_univ_five, Fin.sum_univ_four, e1, e2, e3, e4, d1, d2, d3, d4] at h
  have c1 : ∀ r, (![1,1,1,1,1] : Fin 5 → ℕ) r = 1 := by decide
  have c2 : ∀ r, (![1,1,1,1] : Fin 4 → ℕ) r = 1 := by decide
  simp only [c1, c2, Nat.cast_one, one_mul] at h
  simp only [F43, dot_add, dot_sub, dot_co]
  have h0 : S G (Setoid.ker ((![![0,1,2,3], ![1,0,0,0], ![0,1,0,0], ![0,0,1,0], ![0,0,0,1]] : Fin 5 → Fin 4 → ℕ) 0)) = S G (bl ![0,1,2,3]) := rfl
  rw [h0] at h
  linarith

theorem F41_valid (G : Graph (Fin 4)) : 0 ≤ dot F41 (S G) := by
  have h := contraction (Λ := Fin 2) (R := Fin 2) (![![0,1,2,3], ![0,1,1,0]] : Fin 2 → Fin 4 → Fin 4)
    (![![0,1,2,0], ![0,1,1,2]] : Fin 2 → Fin 4 → ℕ) ![1,1] ![1,1]
    (fun x r => if r = 0 then (if x 1 = 0 ∨ x 0 = 0 ∨ x 0 = 3 then 0 else (x 0).1)
      else (if x 1 = 0 ∧ x 0 = 0 then 0 else if x 1 = 0 ∧ x 0 = 3 then 2 else 1)) (by decide +kernel) (by decide +kernel) G
  have e1 : Setoid.ker ((![![0,1,2,3], ![0,1,1,0]] : Fin 2 → Fin 4 → Fin 4) 0) = bl ![0,1,2,3] := by
    ext a b; revert a b; simp only [Setoid.ker_def]; decide
  have e2 : Setoid.ker ((![![0,1,2,3], ![0,1,1,0]] : Fin 2 → Fin 4 → Fin 4) 1) = bl ![0,1,1,0] := by
    ext a b; revert a b; simp only [Setoid.ker_def]; decide
  rw [Fin.sum_univ_two, Fin.sum_univ_two, e1, e2] at h
  simp only [F41, dot_add, dot_sub, dot_co]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_one, one_mul] at h
  simp only [bl] at h ⊢
  linarith

lemma lift_not_facet {L0 : Type} [Finite L0] [Nonempty L0] [Finite L] [Nonempty L] (p : L → L0) (hp : Surjective p)
    (e P Q : Setoid L0 → ℝ) (m : ℝ) (hm : 0 < m) (hP : ∀ G : Graph L0, 0 ≤ dot P (S G)) (hQ : ∀ G : Graph L0, 0 ≤ dot Q (S G))
    (he : ∀ x, dot e x = m * dot P x + dot Q x) (u v : Graph L0) (hu : 0 < dot P (S u) ∧ dot Q (S u) = 0) (hv : 0 < dot Q (S v)) :
    ¬ IsFacet (multiEntropyCone L) (fun π => lift p e π.1) := by
  have h1 : ∀ (d : Setoid L0 → ℝ) (G : Graph L) (x : {π : Setoid L // π ≠ ⊤} → ℝ), (∀ π, x π = S G π.1) →
      pair (fun π => lift p d π.1) x = dot d (S (merge p G)) := by
    intro d G x hx
    rw [pair_apply, ← dot_lift_S]; simp only [hx]
    exact sum_sub (· ≠ ⊤) (fun π => lift p d π * S G π) fun π h => by rw [not_not.1 h, S_top, mul_zero]
  have h2 : ∀ (d : Setoid L0 → ℝ) (x : {π : Setoid L // π ≠ ⊤} → ℝ), pair (fun π => m * lift p d π.1) x = m * pair (fun π => lift p d π.1) x := by
    intro d x; simp only [pair_apply, mul_sum, mul_assoc]
  obtain ⟨s, hs⟩ := hp.hasRightInverse
  have h3 : ∀ (d : Setoid L0 → ℝ) (G : Graph L0), dot d (S (merge p (merge s G))) = dot d (S G) := fun d G =>
    sum_congr rfl fun π _ => by rw [S_merge, S_merge, ← Setoid.comap_comp, hs.comp_eq_id, Setoid.comap_id]
  refine not_facet_of_sum _ _ (fun π => m * lift p P π.1) (fun π => lift p Q π.1) ?_ ?_ ?_ ?_ ?_
  · rintro x ⟨G, hx⟩; rw [h2, h1 P G x hx]; exact mul_nonneg hm.le (hP _)
  · rintro x ⟨G, hx⟩; rw [h1 Q G x hx]; exact hQ _
  · rintro x ⟨G, hx⟩; rw [h2, h1 P G x hx, h1 Q G x hx, h1 e G x hx, he]
  · refine ⟨fun π => S (merge s u) π.1, ⟨_, fun _ => rfl⟩, ?_, ?_⟩
    · rw [h2, h1 P _ _ fun _ => rfl, h3]; exact mul_pos hm hu.1
    · rw [h1 Q _ _ fun _ => rfl, h3]; exact hu.2
  · exact ⟨fun π => S (merge s v) π.1, ⟨_, fun _ => rfl⟩, by rw [h1 Q _ _ fun _ => rfl, h3]; exact hv⟩

/-- **Subadditivity** `S(A) + S(B) ≥ S(C)`, for any grouping `p` of any number of regions into `A`, `B`, `C`, is not a facet of the
multi-entropy cone. -/
theorem subadditivity_not_facet [Finite L] [Nonempty L] (p : L → Fin 3) (hp : Surjective p) :
    ¬ IsFacet (multiEntropyCone L) (fun π => lift p SA π.1) := by
  refine lift_not_facet p hp SA P3 Q3 2 two_pos P3_valid Q3_valid ?_ (tree ![1,1,0] 0 0) (tree ![1,1,1] 0 0) ?_ ?_
  · intro x; simp only [SA, P3, Q3, dot_add, dot_sub, dot_co]; ring
  · have a1 := S_tree ![1,1,0] 0 0 (![0,1,1] : Fin 3 → ℕ) 1 (by decide +kernel) (by decide +kernel)
    have a2 := S_tree ![1,1,0] 0 0 (![1,0,1] : Fin 3 → ℕ) 1 (by decide +kernel) (by decide +kernel)
    have a3 := S_tree ![1,1,0] 0 0 (![1,1,0] : Fin 3 → ℕ) 0 (by decide +kernel) (by decide +kernel)
    have a4 := S_tree ![1,1,0] 0 0 (![0,1,2] : Fin 3 → ℕ) 1 (by decide +kernel) (by decide +kernel)
    simp only [P3, Q3, dot_add, dot_sub, dot_co, bl, a1, a2, a3, a4]; norm_num
  · have a1 := S_tree ![1,1,1] 0 0 (![0,1,1] : Fin 3 → ℕ) 1 (by decide +kernel) (by decide +kernel)
    have a2 := S_tree ![1,1,1] 0 0 (![1,0,1] : Fin 3 → ℕ) 1 (by decide +kernel) (by decide +kernel)
    have a3 := S_tree ![1,1,1] 0 0 (![1,1,0] : Fin 3 → ℕ) 1 (by decide +kernel) (by decide +kernel)
    have a4 := S_tree ![1,1,1] 0 0 (![0,1,2] : Fin 3 → ℕ) 2 (by decide +kernel) (by decide +kernel)
    simp only [Q3, dot_add, dot_sub, dot_co, bl, a1, a2, a3, a4]; norm_num

/-- **Monogamy** `S(AB) + S(AC) + S(AD) ≥ S(A) + S(B) + S(C) + S(D)`, for any grouping `p` of any number of regions into `A`, `B`, `C`,
`D`, is not a facet of the multi-entropy cone. -/
theorem monogamy_not_facet [Finite L] [Nonempty L] (p : L → Fin 4) (hp : Surjective p) :
    ¬ IsFacet (multiEntropyCone L) (fun π => lift p MMI π.1) := by
  refine lift_not_facet p hp MMI F41 F43 1 one_pos F41_valid F43_valid ?_ (tree ![1,1,0,0] ![0,0,1,1] 1) (tree ![1,1,1,1] 0 0) ?_ ?_
  · intro x; simp only [MMI, F41, F43, dot_add, dot_sub, dot_co]; ring
  · have b := fun f v h1 h2 => S_tree ![1,1,0,0] ![0,0,1,1] 1 (f : Fin 4 → ℕ) v h1 h2
    have a1 := b ![0,1,2,3] 3 (by decide +kernel) (by decide +kernel)
    have a2 := b ![0,1,1,0] 2 (by decide +kernel) (by decide +kernel)
    have a3 := b ![0,1,2,0] 2 (by decide +kernel) (by decide +kernel)
    have a4 := b ![0,1,1,2] 2 (by decide +kernel) (by decide +kernel)
    have a5 := b ![0,0,1,1] 1 (by decide +kernel) (by decide +kernel)
    have a6 := b ![0,1,0,1] 2 (by decide +kernel) (by decide +kernel)
    have a7 := b ![0,1,1,1] 1 (by decide +kernel) (by decide +kernel)
    have a8 := b ![1,0,1,1] 1 (by decide +kernel) (by decide +kernel)
    have a9 := b ![1,1,0,1] 1 (by decide +kernel) (by decide +kernel)
    have a0 := b ![1,1,1,0] 1 (by decide +kernel) (by decide +kernel)
    simp only [F41, F43, dot_add, dot_sub, dot_co, bl, a1, a2, a3, a4, a5, a6, a7, a8, a9, a0]; norm_num
  · have b := fun f v h1 h2 => S_tree ![1,1,1,1] 0 0 (f : Fin 4 → ℕ) v h1 h2
    have a1 := b ![0,1,2,3] 3 (by decide +kernel) (by decide +kernel)
    have a3 := b ![0,1,2,0] 2 (by decide +kernel) (by decide +kernel)
    have a4 := b ![0,1,1,2] 2 (by decide +kernel) (by decide +kernel)
    have a5 := b ![0,0,1,1] 2 (by decide +kernel) (by decide +kernel)
    have a6 := b ![0,1,0,1] 2 (by decide +kernel) (by decide +kernel)
    have a7 := b ![0,1,1,1] 1 (by decide +kernel) (by decide +kernel)
    have a8 := b ![1,0,1,1] 1 (by decide +kernel) (by decide +kernel)
    have a9 := b ![1,1,0,1] 1 (by decide +kernel) (by decide +kernel)
    have a0 := b ![1,1,1,0] 1 (by decide +kernel) (by decide +kernel)
    simp only [F43, dot_add, dot_sub, dot_co, bl, a1, a3, a4, a5, a6, a7, a8, a9, a0]; norm_num

end QGMe
