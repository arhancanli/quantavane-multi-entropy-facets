import Mathlib.Order.Setoid.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # Graphs, minimal multiway cuts, the two cones, facets

`L` is the finite set of regions, purifier included. A partition of `L` is an equivalence relation `π : Setoid L`;
`⊤` is the partition with one block. -/

namespace QGMe
open Finset Module

/-- A finite weighted graph with boundary vertices `L` and internal vertices `I`. Parallel edges and loops are allowed. -/
structure Graph (L : Type) where
  /-- internal vertices -/
  I : Type
  /-- edges -/
  E : Type
  [finI : Fintype I]
  [finE : Fintype E]
  /-- first end of an edge -/
  src : E → L ⊕ I
  /-- second end of an edge -/
  tgt : E → L ⊕ I
  /-- weight of an edge -/
  w : E → ℝ
  w_nonneg : ∀ e, 0 ≤ w e

attribute [instance] Graph.finI Graph.finE

variable {L L' L'' K : Type}

open scoped Classical in
/-- What an edge of weight `w` between two vertices of colours `x`, `y` contributes: `w` if the colours differ, else `0`. -/
noncomputable def cutw (x y : K) (w : ℝ) : ℝ := if x = y then 0 else w

lemma cutw_self (x : K) (w : ℝ) : cutw x x w = 0 := if_pos rfl
lemma cutw_ne {x y : K} (h : x ≠ y) (w : ℝ) : cutw x y w = w := if_neg h
lemma cutw_nonneg (x y : K) {w : ℝ} (h : 0 ≤ w) : 0 ≤ cutw x y w := by
  unfold cutw; split_ifs; exacts [le_rfl, h]
lemma cutw_le (x y : K) {w : ℝ} (h : 0 ≤ w) : cutw x y w ≤ w := by
  unfold cutw; split_ifs; exacts [h, le_rfl]
lemma cutw_map {K' : Type} (r : K → K') (x y : K) {w : ℝ} (h : 0 ≤ w) : cutw (r x) (r y) w ≤ cutw x y w := by
  by_cases hh : x = y
  · rw [hh, cutw_self, cutw_self]
  · rw [cutw_ne hh]; exact cutw_le _ _ h
lemma cutw_inj {K' : Type} {r : K → K'} (hr : Function.Injective r) (x y : K) (w : ℝ) :
    cutw (r x) (r y) w = cutw x y w := by
  by_cases hh : x = y
  · rw [hh, cutw_self, cutw_self]
  · rw [cutw_ne hh, cutw_ne (hr.ne hh)]

/-- Colour the boundary vertices by `f`, the internal ones by `c`: total weight of the edges with two different colours. -/
noncomputable def cost (G : Graph L) (f : L → K) (c : G.I → K) : ℝ :=
  ∑ e, cutw (Sum.elim f c (G.src e)) (Sum.elim f c (G.tgt e)) (G.w e)

/-- `S_G(π)`: the least weight of a multiway cut that induces `π` on the boundary. A multiway cut gives every internal vertex to
one of the blocks of `π`; every boundary vertex lies in its own block. -/
noncomputable def S (G : Graph L) (π : Setoid L) : ℝ :=
  ⨅ c : G.I → Quotient π, cost G (Quotient.mk π) c

/-- Total weight. -/
noncomputable def total (G : Graph L) : ℝ := ∑ e, G.w e

lemma ker_mk (π : Setoid L) : Setoid.ker (Quotient.mk π) = π := by
  ext a b; exact Quotient.eq

lemma cost_nonneg (G : Graph L) (f : L → K) (c : G.I → K) : 0 ≤ cost G f c :=
  sum_nonneg fun e _ => cutw_nonneg _ _ (G.w_nonneg e)

lemma cost_le_total (G : Graph L) (f : L → K) (c : G.I → K) : cost G f c ≤ total G :=
  sum_le_sum fun e _ => cutw_le _ _ (G.w_nonneg e)

/-- Any set of colours may be used: a cut with extra colours is not cheaper. -/
lemma S_le [Finite L] [Nonempty L] (G : Graph L) (f : L → K) (c : G.I → K) :
    S G (Setoid.ker f) ≤ cost G f c := by
  classical
  obtain ⟨l0⟩ := ‹Nonempty L›
  let r : K → Quotient (Setoid.ker f) := fun k =>
    if h : ∃ l, f l = k then Quotient.mk _ h.choose else Quotient.mk _ l0
  have hr : ∀ l, r (f l) = Quotient.mk _ l := by
    intro l
    have h : ∃ l', f l' = f l := ⟨l, rfl⟩
    simp only [r, dif_pos h]
    exact Quotient.sound (show Setoid.ker f _ _ from h.choose_spec)
  have hv : ∀ v : L ⊕ G.I, Sum.elim (Quotient.mk (Setoid.ker f)) (r ∘ c) v = r (Sum.elim f c v) := by
    rintro (l | i)
    · exact (hr l).symm
    · rfl
  refine (ciInf_le (Set.finite_range _).bddBelow (r ∘ c)).trans ?_
  unfold cost
  refine sum_le_sum fun e _ => ?_
  rw [hv, hv]
  exact cutw_map r _ _ (G.w_nonneg e)

/-- The minimum is attained, with the colours of the boundary. -/
lemma S_ex [Finite L] [Nonempty L] (G : Graph L) (f : L → K) :
    ∃ c : G.I → K, cost G f c = S G (Setoid.ker f) := by
  have : Nonempty (Quotient (Setoid.ker f)) := ‹Nonempty L›.map (Quotient.mk _)
  obtain ⟨c0, h0⟩ := Finite.exists_min
    (fun c : G.I → Quotient (Setoid.ker f) => cost G (Quotient.mk _) c)
  refine ⟨Setoid.kerLift f ∘ c0, ?_⟩
  have h1 : S G (Setoid.ker f) = cost G (Quotient.mk _) c0 :=
    le_antisymm (ciInf_le (Set.finite_range _).bddBelow c0) (le_ciInf h0)
  rw [h1]
  have hv : ∀ v : L ⊕ G.I, Sum.elim f (Setoid.kerLift f ∘ c0) v
      = Setoid.kerLift f (Sum.elim (Quotient.mk _) c0 v) := by
    rintro (l | i) <;> rfl
  unfold cost
  refine sum_congr rfl fun e _ => ?_
  rw [hv, hv]
  exact cutw_inj (Setoid.kerLift_injective f) _ _ _

lemma S_nonneg [Finite L] [Nonempty L] (G : Graph L) (π : Setoid L) : 0 ≤ S G π := by
  obtain ⟨c, hc⟩ := S_ex G (Quotient.mk π)
  rw [ker_mk] at hc
  rw [← hc]; exact cost_nonneg _ _ _

lemma S_le_total [Finite L] [Nonempty L] (G : Graph L) (π : Setoid L) : S G π ≤ total G := by
  obtain ⟨c, hc⟩ := S_ex G (Quotient.mk π)
  rw [ker_mk] at hc
  rw [← hc]; exact cost_le_total _ _ _

lemma S_top [Finite L] [Nonempty L] (G : Graph L) : S G ⊤ = 0 := by
  refine le_antisymm ?_ (S_nonneg _ _)
  have h : (⊤ : Setoid L) = Setoid.ker (fun _ => ()) := by ext; simp [Setoid.ker_def]
  rw [h]
  refine (S_le G (fun _ => ()) (fun _ => ())).trans (le_of_eq ?_)
  exact sum_eq_zero fun e _ => cutw_self _ _

/-! ### Operations on graphs -/

/-- Rename or identify boundary vertices along `p`. -/
def merge (p : L → L') (G : Graph L) : Graph L' where
  I := G.I
  E := G.E
  src e := Sum.map p id (G.src e)
  tgt e := Sum.map p id (G.tgt e)
  w := G.w
  w_nonneg := G.w_nonneg

lemma S_merge [Finite L] [Finite L'] [Nonempty L] (p : L → L') (G : Graph L) (π : Setoid L') :
    S (merge p G) π = S G (Setoid.comap p π) := by
  have : Nonempty L' := ‹Nonempty L›.map p
  have hv : ∀ (c : G.I → Quotient π) (v : L ⊕ G.I), Sum.elim (Quotient.mk π) c (Sum.map p id v)
      = Sum.elim (Quotient.mk π ∘ p) c v := by
    rintro c (l | i) <;> rfl
  have hc : ∀ c : G.I → Quotient π, cost (merge p G) (Quotient.mk π) c = cost G (Quotient.mk π ∘ p) c := by
    intro c
    refine sum_congr rfl fun e _ => ?_
    show cutw (Sum.elim (Quotient.mk π) c (Sum.map p id (G.src e))) (Sum.elim (Quotient.mk π) c (Sum.map p id (G.tgt e))) (G.w e) = _
    rw [hv, hv]
  have hk : Setoid.comap p π = Setoid.ker (Quotient.mk π ∘ p) := by
    ext a b; exact (Quotient.eq (r := π) (x := p a) (y := p b)).symm
  have hπ := ker_mk π
  apply le_antisymm
  · obtain ⟨c, h⟩ := S_ex G (Quotient.mk π ∘ p)
    rw [hk, ← h, ← hc c]
    conv_lhs => rw [← hπ]
    exact S_le (merge p G) _ c
  · obtain ⟨c, h⟩ := S_ex (merge p G) (Quotient.mk π)
    rw [hπ] at h
    rw [hk, ← h, hc c]
    exact S_le G _ c

/-- Glue two graphs at their boundary vertices. -/
def glue (G H : Graph L) : Graph L where
  I := G.I ⊕ H.I
  E := G.E ⊕ H.E
  src := Sum.elim (fun e => Sum.map id Sum.inl (G.src e)) (fun e => Sum.map id Sum.inr (H.src e))
  tgt := Sum.elim (fun e => Sum.map id Sum.inl (G.tgt e)) (fun e => Sum.map id Sum.inr (H.tgt e))
  w := Sum.elim G.w H.w
  w_nonneg := by rintro (e | e); exacts [G.w_nonneg e, H.w_nonneg e]

lemma cost_glue (G H : Graph L) (f : L → K) (c : G.I ⊕ H.I → K) :
    cost (glue G H) f c = cost G f (c ∘ Sum.inl) + cost H f (c ∘ Sum.inr) := by
  have h1 : ∀ v : L ⊕ G.I, Sum.elim f c (Sum.map id Sum.inl v) = Sum.elim f (c ∘ Sum.inl) v := by
    rintro (l | i) <;> rfl
  have h2 : ∀ v : L ⊕ H.I, Sum.elim f c (Sum.map id Sum.inr v) = Sum.elim f (c ∘ Sum.inr) v := by
    rintro (l | i) <;> rfl
  have h : cost (glue G H) f c = ∑ e : G.E ⊕ H.E,
      cutw (Sum.elim f c (Sum.elim (fun e => Sum.map id Sum.inl (G.src e)) (fun e => Sum.map id Sum.inr (H.src e)) e))
        (Sum.elim f c (Sum.elim (fun e => Sum.map id Sum.inl (G.tgt e)) (fun e => Sum.map id Sum.inr (H.tgt e)) e))
        (Sum.elim G.w H.w e) := rfl
  rw [h, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, h1, h2]
  rfl

lemma S_glue [Finite L] [Nonempty L] (G H : Graph L) (π : Setoid L) :
    S (glue G H) π = S G π + S H π := by
  have hπ := ker_mk π
  rw [← hπ]
  apply le_antisymm
  · obtain ⟨c, h⟩ := S_ex G (Quotient.mk π)
    obtain ⟨d, h'⟩ := S_ex H (Quotient.mk π)
    rw [← h, ← h']
    exact (S_le (glue G H) _ (Sum.elim c d)).trans (le_of_eq (cost_glue G H _ _))
  · obtain ⟨c, h⟩ := S_ex (glue G H) (Quotient.mk π)
    rw [← h]
    exact (add_le_add (S_le _ _ _) (S_le _ _ _)).trans (le_of_eq (cost_glue G H _ c).symm)

/-- Multiply all weights by `a`. -/
def scale (a : ℝ) (ha : 0 ≤ a) (G : Graph L) : Graph L where
  I := G.I
  E := G.E
  src := G.src
  tgt := G.tgt
  w e := a * G.w e
  w_nonneg e := mul_nonneg ha (G.w_nonneg e)

lemma cost_scale (a : ℝ) (ha : 0 ≤ a) (G : Graph L) (f : L → K) (c : G.I → K) :
    cost (scale a ha G) f c = a * cost G f c := by
  unfold cost
  rw [mul_sum]
  refine sum_congr rfl fun e _ => ?_
  show cutw (Sum.elim f c (G.src e)) (Sum.elim f c (G.tgt e)) (a * G.w e) = _
  unfold cutw
  split_ifs
  · rw [mul_zero]
  · rfl

lemma S_scale [Finite L] [Nonempty L] (a : ℝ) (ha : 0 ≤ a) (G : Graph L) (π : Setoid L) :
    S (scale a ha G) π = a * S G π := by
  have hπ := ker_mk π
  rw [← hπ]
  apply le_antisymm
  · obtain ⟨c, h⟩ := S_ex G (Quotient.mk π)
    rw [← h, ← cost_scale a ha]
    exact S_le (scale a ha G) _ c
  · obtain ⟨c, h⟩ := S_ex (scale a ha G) (Quotient.mk π)
    rw [← h]
    exact (mul_le_mul_of_nonneg_left (S_le G _ c) ha).trans (le_of_eq (cost_scale a ha G _ c).symm)

/-- The graph with one edge of weight `β` between the boundary vertices `i` and `j`: a Bell pair if `β = 1`. -/
def bell (i j : L) (β : ℝ) (hβ : 0 ≤ β) : Graph L where
  I := Empty
  E := Unit
  src _ := Sum.inl i
  tgt _ := Sum.inl j
  w _ := β
  w_nonneg _ := hβ

open scoped Classical in
lemma S_bell [Finite L] [Nonempty L] (i j : L) (β : ℝ) (hβ : 0 ≤ β) (π : Setoid L) :
    S (bell i j β hβ) π = if π i j then 0 else β := by
  obtain ⟨c, h⟩ := S_ex (bell i j β hβ) (Quotient.mk π)
  rw [ker_mk] at h
  rw [← h]
  have h1 : (Quotient.mk π i = Quotient.mk π j) ↔ π i j := Quotient.eq
  have h2 : cost (bell i j β hβ) (Quotient.mk π) c = ∑ _e : Unit, cutw (Quotient.mk π i) (Quotient.mk π j) β := rfl
  rw [h2, Fintype.sum_unique]
  by_cases hh : π i j
  · rw [if_pos hh, h1.2 hh, cutw_self]
  · rw [if_neg hh, cutw_ne (fun h => hh (h1.1 h))]

/-- The graph without edges. -/
def edgeless (L : Type) : Graph L where
  I := Empty
  E := Empty
  src := Empty.elim
  tgt := Empty.elim
  w := Empty.elim
  w_nonneg e := e.elim

lemma S_edgeless [Finite L] [Nonempty L] (π : Setoid L) : S (edgeless L) π = 0 := by
  obtain ⟨c, h⟩ := S_ex (edgeless L) (Quotient.mk π)
  rw [ker_mk] at h
  rw [← h]
  have : IsEmpty (edgeless L).E := inferInstanceAs (IsEmpty Empty)
  exact Fintype.sum_empty _

/-! ### Functionals and cones -/

instance [Finite L] : Finite (Setoid L) :=
  Finite.of_injective (fun s : Setoid L => (fun a b => s a b : L → L → Prop)) fun s t h => by
    ext a b; exact iff_of_eq (congrFun (congrFun h a) b)

noncomputable instance [Finite L] : Fintype (Setoid L) := Fintype.ofFinite _
noncomputable instance [Finite L] (p : Setoid L → Prop) : Fintype {π : Setoid L // p π} := Fintype.ofFinite _

/-- The linear functional with coefficients `e`. -/
def pair {ι : Type} [Fintype ι] (e : ι → ℝ) : (ι → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ i, e i * x i
  map_add' x y := by simp [mul_add, sum_add_distrib]
  map_smul' a x := by simp [mul_sum, mul_left_comm]

lemma pair_apply {ι : Type} [Fintype ι] (e x : ι → ℝ) : pair e x = ∑ i, e i * x i := rfl

/-- The vectors of all graphs on the coordinates in `p`. -/
def coneOn (p : Setoid L → Prop) : Set ({π : Setoid L // p π} → ℝ) :=
  {x | ∃ G : Graph L, ∀ π, x π = S G π.1}

/-- The multi-entropy cone `C_L`: one coordinate for every partition of `L` into at least two blocks. -/
def multiEntropyCone (L : Type) : Set ({π : Setoid L // π ≠ ⊤} → ℝ) := coneOn (· ≠ ⊤)

/-- `π` has exactly two blocks. -/
def TwoBlocks (π : Setoid L) : Prop := ∃ i j, ¬ π i j ∧ ∀ k, π k i ∨ π k j

/-- The entropy cone `H_L`: one coordinate for every partition of `L` into exactly two blocks. -/
def entropyCone (L : Type) : Set ({π : Setoid L // TwoBlocks π} → ℝ) := coneOn TwoBlocks

/-- `e ≥ 0` is a facet of the cone `C`: it holds on `C`, and the face `e = 0` has one dimension less than `C`. -/
def IsFacet {ι : Type} [Fintype ι] (C : Set (ι → ℝ)) (e : ι → ℝ) : Prop :=
  (∀ x ∈ C, 0 ≤ pair e x) ∧
    finrank ℝ (Submodule.span ℝ {x ∈ C | pair e x = 0}) + 1 = finrank ℝ (Submodule.span ℝ C)

/-- Both sets are convex cones. -/
theorem coneOn_convex [Finite L] [Nonempty L] (p : Setoid L → Prop) :
    (0 : {π : Setoid L // p π} → ℝ) ∈ coneOn p ∧ (∀ x ∈ coneOn p, ∀ y ∈ coneOn p, x + y ∈ coneOn p) ∧
    ∀ a : ℝ, 0 ≤ a → ∀ x ∈ coneOn p, a • x ∈ coneOn p := by
  refine ⟨⟨edgeless L, fun π => (S_edgeless _).symm⟩, ?_, ?_⟩
  · rintro x ⟨G, hG⟩ y ⟨H, hH⟩
    exact ⟨glue G H, fun π => by rw [S_glue, Pi.add_apply, hG, hH]⟩
  · rintro a ha x ⟨G, hG⟩
    exact ⟨scale a ha G, fun π => by rw [S_scale, Pi.smul_apply, hG, smul_eq_mul]⟩

/-- Facet criterion: if every functional that vanishes on the face is a multiple of `e`, then `e` is a facet, the face spans the
hyperplane `e = 0`, and the cone is full-dimensional. -/
theorem facet_of_rigid {ι : Type} [Fintype ι] (C : Set (ι → ℝ)) (e : ι → ℝ) (hv : ∀ x ∈ C, 0 ≤ pair e x)
    (hpos : ∃ x ∈ C, 0 < pair e x)
    (hr : ∀ φ : ι → ℝ, (∀ x ∈ C, pair e x = 0 → pair φ x = 0) → ∃ c : ℝ, ∀ i, φ i = c * e i) :
    IsFacet C e ∧ Submodule.span ℝ {x ∈ C | pair e x = 0} = LinearMap.ker (pair e) ∧ Submodule.span ℝ C = ⊤ := by
  classical
  obtain ⟨y, hy, hp⟩ := hpos
  have key : ∀ F : (ι → ℝ) →ₗ[ℝ] ℝ, (∀ x ∈ C, pair e x = 0 → F x = 0) → ∃ c : ℝ, ∀ x, F x = c * pair e x := by
    intro F hF
    have h1 : ∀ x, F x = pair (fun i => F (Pi.single i 1)) x := by
      intro x
      have hx : x = ∑ i, x i • (Pi.single i (1 : ℝ) : ι → ℝ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hx]
      rw [map_sum, pair_apply]
      exact sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
    obtain ⟨c, hc⟩ := hr _ (fun x hx h0 => by rw [← h1]; exact hF x hx h0)
    refine ⟨c, fun x => ?_⟩
    rw [h1]
    simp only [pair_apply, hc, mul_sum, mul_assoc]
  have h1 : Submodule.span ℝ {x ∈ C | pair e x = 0} = LinearMap.ker (pair e) := by
    apply le_antisymm
    · exact Submodule.span_le.2 fun x hx => hx.2
    · intro x hx
      by_contra hn
      obtain ⟨F, hF, hle⟩ := Submodule.exists_le_ker_of_notMem hn
      obtain ⟨c, hc⟩ := key F (fun y hy h0 => hle (Submodule.subset_span ⟨hy, h0⟩))
      exact hF (by rw [hc, LinearMap.mem_ker.1 hx, mul_zero])
  have h2 : Submodule.span ℝ C = ⊤ := by
    rw [eq_top_iff]
    intro x _
    by_contra hn
    obtain ⟨F, hF, hle⟩ := Submodule.exists_le_ker_of_notMem hn
    obtain ⟨c, hc⟩ := key F (fun y hy _ => hle (Submodule.subset_span hy))
    have h0 : F y = 0 := hle (Submodule.subset_span hy)
    rw [hc] at h0
    have hc0 : c = 0 := (mul_eq_zero.1 h0).resolve_right hp.ne'
    exact hF (by rw [hc, hc0, zero_mul])
  refine ⟨⟨hv, ?_⟩, h1, h2⟩
  rw [h1, h2]
  have h3 := LinearMap.finrank_range_add_finrank_ker (pair e)
  have h4 : LinearMap.range (pair e) = ⊤ := by
    refine LinearMap.range_eq_top.2 fun t => ⟨(t / pair e y) • y, ?_⟩
    rw [map_smul, smul_eq_mul]
    field_simp
  rw [h4, finrank_top, finrank_self] at h3
  rw [finrank_top]
  omega

/-- If `e = P + Q` on `C` with `P, Q ≥ 0` on `C`, and `P, Q` are independent on `C`, then `e` is not a facet. -/
theorem not_facet_of_sum {ι : Type} [Fintype ι] (C : Set (ι → ℝ)) (e P Q : ι → ℝ)
    (hP : ∀ x ∈ C, 0 ≤ pair P x) (hQ : ∀ x ∈ C, 0 ≤ pair Q x) (he : ∀ x ∈ C, pair e x = pair P x + pair Q x)
    (hu : ∃ u ∈ C, 0 < pair P u ∧ pair Q u = 0) (hv : ∃ v ∈ C, 0 < pair Q v) : ¬ IsFacet C e := by
  rintro ⟨-, h⟩
  obtain ⟨u, huC, hu1, hu2⟩ := hu
  obtain ⟨v, hvC, hv1⟩ := hv
  set F := Submodule.span ℝ {x ∈ C | pair e x = 0} with hF
  have hz : ∀ x ∈ {x ∈ C | pair e x = 0}, pair P x = 0 ∧ pair Q x = 0 := by
    rintro x ⟨hx, h0⟩
    have a := hP x hx; have b := hQ x hx; have c := he x hx
    constructor <;> linarith
  have hFP : F ≤ LinearMap.ker (pair P) := Submodule.span_le.2 fun x hx => (hz x hx).1
  have hFQ : F ≤ LinearMap.ker (pair Q) := Submodule.span_le.2 fun x hx => (hz x hx).2
  have hFC : F ≤ Submodule.span ℝ C := Submodule.span_mono fun x hx => hx.1
  have huM : u ∈ F ⊔ Submodule.span ℝ {u} := Submodule.mem_sup_right (Submodule.mem_span_singleton_self u)
  have h1 : F < F ⊔ Submodule.span ℝ {u} := lt_of_le_of_ne le_sup_left fun hh => by
    rw [← hh] at huM
    exact hu1.ne' (hFP huM)
  have h2 : F ⊔ Submodule.span ℝ {u} < Submodule.span ℝ C := by
    refine lt_of_le_of_ne (sup_le hFC ?_) fun hh => ?_
    · rw [Submodule.span_singleton_le_iff_mem]; exact Submodule.subset_span huC
    · have hvM : v ∈ F ⊔ Submodule.span ℝ {u} := by rw [hh]; exact Submodule.subset_span hvC
      have hle : F ⊔ Submodule.span ℝ {u} ≤ LinearMap.ker (pair Q) :=
        sup_le hFQ (by rw [Submodule.span_singleton_le_iff_mem]; exact hu2)
      exact hv1.ne' (hle hvM)
  have a := Submodule.finrank_lt_finrank_of_lt h1
  have b := Submodule.finrank_lt_finrank_of_lt h2
  omega

/-! ### Functionals on all partitions, lifts -/

/-- `∑ e_π x_π` over all partitions. The coordinate of the partition with one block is always `0` for graphs. -/
noncomputable def dot [Finite L] (e x : Setoid L → ℝ) : ℝ := ∑ π, e π * x π

lemma sum_sub [Finite L] (p : Setoid L → Prop) (f : Setoid L → ℝ) (h : ∀ π, ¬ p π → f π = 0) :
    ∑ i : {π // p π}, f i.1 = ∑ π, f π := by
  classical
  rw [← Finset.sum_subtype (univ.filter p) (by simp) f, sum_filter]
  exact sum_congr rfl fun π _ => by split_ifs with hp; exacts [rfl, (h π hp).symm]

open scoped Classical in
/-- The lift of `e` along `p : L' → L`: `(lift p e)(S) = e(S ∘ p⁻¹)`, every region is replaced by a group of regions. -/
noncomputable def lift [Finite L] (p : L' → L) (e : Setoid L → ℝ) : Setoid L' → ℝ :=
  fun π' => ∑ π, if Setoid.comap p π = π' then e π else 0

lemma dot_lift [Finite L] [Finite L'] (p : L' → L) (e : Setoid L → ℝ) (x : Setoid L' → ℝ) :
    dot (lift p e) x = dot e (fun π => x (Setoid.comap p π)) := by
  classical
  unfold dot lift
  simp_rw [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun π _ => ?_
  simp only [ite_mul, zero_mul]
  rw [Finset.sum_ite_eq]; simp

lemma dot_lift_S [Finite L] [Finite L'] [Nonempty L'] (p : L' → L) (e : Setoid L → ℝ) (G : Graph L') :
    dot (lift p e) (S G) = dot e (S (merge p G)) := by
  rw [dot_lift]
  exact sum_congr rfl fun π _ => by rw [S_merge]

lemma lift_comap [Finite L] (p : L' → L) (hp : Function.Surjective p) (e : Setoid L → ℝ) (π : Setoid L) :
    lift p e (Setoid.comap p π) = e π := by
  classical
  unfold lift
  simp only [(Setoid.comap_injective p hp).eq_iff]
  simp

lemma lift_lift [Finite L] [Finite L'] (p : L'' → L') (q : L' → L) (e : Setoid L → ℝ) :
    lift p (lift q e) = lift (q ∘ p) e := by
  classical
  ext π'
  have h1 : ∀ ρ : Setoid L', (if Setoid.comap p ρ = π' then lift q e ρ else 0)
      = ∑ π, if Setoid.comap q π = ρ then (if Setoid.comap p ρ = π' then e π else 0) else 0 := by
    intro ρ
    by_cases h : Setoid.comap p ρ = π' <;> simp [h, lift]
  show ∑ ρ, (if Setoid.comap p ρ = π' then lift q e ρ else 0) = _
  simp only [h1]
  rw [sum_comm]
  refine sum_congr rfl fun π _ => ?_
  rw [Finset.sum_ite_eq]
  simp only [mem_univ, if_true]
  rfl

end QGMe
