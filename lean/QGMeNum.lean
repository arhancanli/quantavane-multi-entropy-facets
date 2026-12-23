import QGMeSmall
import Batteries.Data.Nat.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.IntervalCases

/-! # The certificate for six regions

Vectors with 202 small entries are stored as one natural number in base 256 (`pk`). The kernel checks a graph for all 202 partitions
at once: `chk`. The independence of 201 vectors is checked modulo 2 with an explicit inverse matrix: `inv`. -/

namespace QGMe
open Finset Module Function

/-! ### Packed vectors -/

/-- The vector `f 0, …, f (n-1)` as a number in base 256. -/
def pk : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n + 1, f => pk n f + f n * 256 ^ n

/-- Entry `k`. -/
def dg (v k : ℕ) : ℕ := v / 256 ^ k % 256

lemma pk_add (n : ℕ) (f g : ℕ → ℕ) : pk n f + pk n g = pk n (fun k => f k + g k) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [pk]; rw [← ih]; ring
lemma pk_mul (n c : ℕ) (f : ℕ → ℕ) : c * pk n f = pk n (fun k => c * f k) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [pk]; rw [← ih]; ring
lemma pk_congr (n : ℕ) (f g : ℕ → ℕ) (h : ∀ k < n, f k = g k) : pk n f = pk n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [pk]; rw [ih fun k hk => h k (by omega), h n (by omega)]
lemma pk_lt (n : ℕ) (f : ℕ → ℕ) (h : ∀ k < n, f k < 256) : pk n f < 256 ^ n := by
  induction n with
  | zero => simp [pk]
  | succ n ih =>
    simp only [pk]
    have h1 := ih fun k hk => h k (by omega)
    have h2 := h n (by omega)
    have h3 : f n * 256 ^ n ≤ 255 * 256 ^ n := Nat.mul_le_mul_right _ (by omega)
    rw [pow_succ]; omega
lemma dg_pk (n : ℕ) (f : ℕ → ℕ) (h : ∀ k < n, f k < 256) : ∀ k < n, dg (pk n f) k = f k := by
  induction n with
  | zero => intro k hk; omega
  | succ n ih =>
    intro k hk
    have h1 := pk_lt n f fun k hk => h k (by omega)
    unfold dg pk
    rcases Nat.lt_or_ge k n with hkn | hkn
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hkn
      have e : f (k + m + 1) * 256 ^ (k + m + 1) = 256 ^ k * (f (k + m + 1) * 256 ^ m * 256) := by ring
      rw [e, Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_right]
      exact ih (fun k hk => h k (by omega)) k hkn
    · have : k = n := by omega
      subst this
      rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt h1, zero_add]
      exact Nat.mod_eq_of_lt (h k (by omega))
lemma pk_dg (n v : ℕ) : pk n (dg v) = v % 256 ^ n := by
  induction n with
  | zero => simp [pk, Nat.mod_one]
  | succ n ih => simp only [pk]; rw [ih, dg, Nat.mod_pow_succ]; ring

lemma testBit_dg (X k i : ℕ) (hi : i < 8) : (dg X k).testBit i = X.testBit (8 * k + i) := by
  have h1 : (256 : ℕ) ^ k = 2 ^ (8 * k) := by rw [pow_mul]; norm_num
  have h2 : (256 : ℕ) = 2 ^ 8 := rfl
  unfold dg
  rw [h1]
  conv_lhs => rw [h2]
  rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, add_comm i]
  simp [hi]
lemma testBit_seven (d : ℕ) (h : d < 256) : d.testBit 7 = decide (128 ≤ d) := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  congr 1
  apply propext
  constructor <;> intro _ <;> omega

/-! ### The 202 partitions of six regions -/

/-- Six octal digits per partition: the names of the blocks of the regions `A, …, E, O`; a block is named by its least region. -/
def CODE : ℕ := 0x4122c68891a21c68851a20c68811a22b6886da2136882da203688a9a21a68849a20a68809a22968865a21168825a201688a1a21868841a20868801a22c488912214488312204488a92212488292202488a52211488252201488a12210488212200488b0a22428850a20c28810a22a28848a20a28808a22928844a20928804a22828840a20828800a22c088902214088302204088a82212088282202088a42211088242201088a02210088202200088b1922464871920c64811922b6486d920b6480d922964865920964805922864861920864801922c24890920c248109229248249201248a0920824800922c04890120c048101229048241228048201200048b1822460871820c60811822b6086d820b6080d822960865820960805822860861820860801822c20890820c208108229208248201208a0820820800822c00890020c008100229008240201008a0020800800022c68091a01c68051a004680ada01b6804da003680a9a01a68049a002680a1a01868041a000680b12024480512004480a92012480092028480412000480b02024080502004080a82012080082028080402000080b18024600718004600ad801b6000d8028600618000600b00024000100028000
/-- The digits of partition `k`. -/
def code8 (k : ℕ) : ℕ := CODE >>> (18 * k) % 262144
/-- The block of region `i` in partition `k`. -/
def nm (k : ℕ) (i : Fin 6) : ℕ := code8 k / 8 ^ i.1 % 8
/-- Partition `k`. -/
def part (k : ℕ) : Setoid (Fin 6) := Setoid.ker (nm k)

lemma nm_ok : ∀ k < 202, ∀ i : Fin 6, nm k i ≤ i.1 ∧ nm k (Fin.ofNat 6 (nm k i)) = nm k i := by decide +kernel
lemma code8_ne : ∀ j < 202, ∀ k < j, code8 j ≠ code8 k := by decide +kernel

lemma nm_inj (j k : ℕ) (hj : j < 202) (hk : k < 202) (h : part j = part k) : j = k := by
  have key : ∀ j k, j < 202 → k < 202 → part j = part k → ∀ i, nm k i ≤ nm j i := by
    intro j k hj hk h i
    have h1 := nm_ok j hj i
    have h2 : part j (Fin.ofNat 6 (nm j i)) i := h1.2
    rw [h] at h2
    have h3 : nm k (Fin.ofNat 6 (nm j i)) = nm k i := h2
    rw [← h3]
    refine (nm_ok k hk _).1.trans ?_
    simp only [Fin.ofNat]
    exact Nat.mod_le _ _
  have h1 : ∀ i, nm j i = nm k i := fun i => le_antisymm (key k j hk hj h.symm i) (key j k hj hk h i)
  have h2 : code8 j = code8 k := by
    have a0 := h1 0; have a1 := h1 1; have a2 := h1 2; have a3 := h1 3; have a4 := h1 4; have a5 := h1 5
    have b1 : code8 j < 262144 := Nat.mod_lt _ (by norm_num)
    have b2 : code8 k < 262144 := Nat.mod_lt _ (by norm_num)
    simp only [nm, Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 6).1 = 3 from rfl, show (4 : Fin 6).1 = 4 from rfl,
      show (5 : Fin 6).1 = 5 from rfl] at a0 a1 a2 a3 a4 a5
    norm_num at a0 a1 a2 a3 a4 a5
    omega
  rcases Nat.lt_trichotomy j k with hh | hh | hh
  · exact absurd h2.symm (code8_ne k hk j hh)
  · exact hh
  · exact absurd h2 (code8_ne j hj k hh)

/-- Names of blocks that are normal (`f (f i) = f i`) belong to the partition with one block or are in the list. -/
def codeOk (r1 r2 r3 r4 r5 : ℕ) : Prop :=
  (∀ i < 6, [0, r1, r2, r3, r4, r5].getD ([0, r1, r2, r3, r4, r5].getD i 0) 0 = [0, r1, r2, r3, r4, r5].getD i 0) →
    (r1 = 0 ∧ r2 = 0 ∧ r3 = 0 ∧ r4 = 0 ∧ r5 = 0) ∨
      ∃ k < 202, code8 k = 8 * r1 + 64 * r2 + 512 * r3 + 4096 * r4 + 32768 * r5
instance (r1 r2 r3 r4 r5 : ℕ) : Decidable (codeOk r1 r2 r3 r4 r5) := by unfold codeOk; infer_instance
lemma complete_ok : ∀ r1 < 2, ∀ r2 < 3, ∀ r3 < 4, ∀ r4 < 5, ∀ r5 < 6, codeOk r1 r2 r3 r4 r5 := by decide +kernel

/-- Every partition with at least two blocks is in the list. -/
lemma part_complete (π : Setoid (Fin 6)) (hπ : π ≠ ⊤) : ∃ k < 202, part k = π := by
  classical
  let F : Fin 6 → Finset (Fin 6) := fun i => univ.filter fun j => π j i
  have hF : ∀ i, (F i).Nonempty := fun i => ⟨i, by simp only [F, mem_filter, mem_univ, true_and]; exact π.refl' i⟩
  let r : Fin 6 → Fin 6 := fun i => (F i).min' (hF i)
  have r1 : ∀ i, r i ≤ i := fun i => min'_le _ _ (by simp only [F, mem_filter, mem_univ, true_and]; exact π.refl' i)
  have r2 : ∀ i, π (r i) i := fun i => (mem_filter.1 (min'_mem (F i) (hF i))).2
  have r3 : ∀ i j, π i j → r i = r j := by
    intro i j h
    have : F i = F j := by
      ext l; simp only [F, mem_filter, mem_univ, true_and]
      exact ⟨fun h' => π.trans' h' h, fun h' => π.trans' h' (π.symm' h)⟩
    simp only [r, this]
  have r4 : ∀ i, r (r i) = r i := fun i => r3 _ _ (r2 i)
  have r5 : ∀ i j, r i = r j ↔ π i j := fun i j =>
    ⟨fun h => π.trans' (π.symm' (r2 i)) (h ▸ r2 j), r3 i j⟩
  have h0 : (r 0).1 = 0 := Nat.le_zero.1 (r1 0)
  have l1 : (r 1).1 < 2 := Nat.lt_succ_of_le (r1 1)
  have l2 : (r 2).1 < 3 := Nat.lt_succ_of_le (r1 2)
  have l3 : (r 3).1 < 4 := Nat.lt_succ_of_le (r1 3)
  have l4 : (r 4).1 < 5 := Nat.lt_succ_of_le (r1 4)
  have l5 : (r 5).1 < 6 := Nat.lt_succ_of_le (r1 5)
  have hg : ∀ i : Fin 6, [0, (r 1).1, (r 2).1, (r 3).1, (r 4).1, (r 5).1].getD i.1 0 = (r i).1 := by
    intro i; fin_cases i
    · exact h0.symm
    all_goals rfl
  have hc := complete_ok _ l1 _ l2 _ l3 _ l4 _ l5 (fun i hi => by
    rw [hg ⟨i, hi⟩, hg (r ⟨i, hi⟩), r4])
  rcases hc with ⟨c1, c2, c3, c4, c5⟩ | ⟨k, hk, hc⟩
  · exfalso
    refine hπ (Setoid.eq_top_iff.2 fun x y => (r5 x y).1 (Fin.ext ?_))
    have : ∀ i : Fin 6, (r i).1 = 0 := by intro i; fin_cases i <;> assumption
    rw [this, this]
  · refine ⟨k, hk, ?_⟩
    have hn : ∀ i, nm k i = (r i).1 := by
      intro i
      unfold nm
      rw [hc]
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.val_zero, Fin.val_one, Fin.val_two,
        show (3 : Fin 6).1 = 3 from rfl, show (4 : Fin 6).1 = 4 from rfl, show (5 : Fin 6).1 = 5 from rfl] <;> norm_num <;> omega
    ext a b
    show nm k a = nm k b ↔ π a b
    rw [hn, hn, ← r5, Fin.ext_iff]

/-- A sum over all coordinates as a sum over the list. -/
lemma dot_eq_list (φ : Setoid (Fin 6) → ℝ) (G : Graph (Fin 6)) :
    dot φ (S G) = ∑ k ∈ range 202, φ (part k) * S G (part k) := by
  classical
  have h1 : (univ.filter fun π : Setoid (Fin 6) => π ≠ ⊤) = (range 202).image part := by
    ext π
    simp only [mem_filter, mem_univ, true_and, mem_image, mem_range]
    constructor
    · exact fun h => part_complete π h
    · rintro ⟨k, hk, rfl⟩ h
      have h2 : part k 0 1 ∧ part k 0 2 ∧ part k 0 3 ∧ part k 0 4 ∧ part k 0 5 := by
        rw [h]; exact ⟨trivial, trivial, trivial, trivial, trivial⟩
      have h3 : ∀ k < 202, ¬ (nm k 0 = nm k 1 ∧ nm k 0 = nm k 2 ∧ nm k 0 = nm k 3 ∧ nm k 0 = nm k 4 ∧ nm k 0 = nm k 5) := by
        decide +kernel
      exact h3 k hk h2
  rw [← sum_image (f := fun π => φ π * S G π) (fun j hj k hk h => nm_inj j k (mem_range.1 hj) (mem_range.1 hk) h), ← h1, sum_filter]
  refine sum_congr rfl fun π _ => ?_
  split_ifs with h
  · rfl
  · rw [not_not.1 h, S_top, mul_zero]

/-! ### All multiway cuts of one graph -/

/-- `0` or `1`: does partition `k` separate the regions `x` and `y`? -/
def sepv (x y : Fin 6) (k : ℕ) : ℕ := if nm k x = nm k y then 0 else 1
/-- The 36 packed vectors `sepv x y`. -/
def SEPL : List ℕ := [0x0,
  0x1010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x1010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010100000000000000000000000000000000000000000000000000000000000000000000000000010101010101010101010101010101010101010101010101010101010101010101010101010000000000000000000000000000,
  0x10101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101000000000000000000000000000000000001010101010101010101010101010101010101010101010101010100000000000000000001010101010101010101010101010101010101010101010101010100000000000000000000010101010101010101010101010101010101010101010101010101000000000000000000000101010101010101010100000000,
  0x1010101010101010101010101010101010101010101000000000001010101010101010101010101000000000101010101010101010101010100000000010101010101010101010101010000000001010101010101010101010101000000000101010101010100000001010101010100000001010101010101010101010101000000000101010101010100000001010101010101000000010101010101010101010101010000000001010101010101000000010101010101010000000101010101010100000001010100,
  0x10101010100010101010001010101000101010100010101010001010101000101010001010100010101000101010100010101000101010001010100010101010001010100010101000101010001010101000101010001010100010101000101010001010001010001010100010101010001010101000101010001010100010101000101010001010001010001010100010100010100010101010001010100010101000101010001010100010100010100010101000101000101000101010001010001010001010001,
  0x1010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x0,
  0x10101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010100000000000000000000000000000000000000000000000000000000000000000000000001010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010000000000000000000000000000,
  0x1010101010101010101010101010101010101010101010101010101010101010101010101010101010101010000000000000000000000000000000000010101010101010101010101010101010101010101010101010101010101010101010000000000000000000001010101010101010101010101010101010101010101010101010000000000000000000001010101010101010101010101010101010101010101010101010101010101010101010101000000000000000000000101010101010101010100000000,
  0x10101010101010101010101010101010000000000010101010101010101010101010100000000010101010101010101010101010000000001010101010101010101010101000000000101010101010101010101010100000000010101010101010100000001010101010101000001010101010101010101010100000000010101010101010100000001010101010101000000010101010101010101010101010101010000000001010101010101000000010101010101010000000101010101010100000001010100,
  0x1010101010001010101000101010100010101010001010101000101010100010101000101010001010100010101010001010100010101000101010001010101000101010001010100010101000101010100010101000101010001010100010101000101000101000101010001010001000101010100010101000101010001010100010101000101000101000101010001010001010001010101010001010100010101000101010001010100010100010100010101000101000101000101010001010001010001010001,
  0x1010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010100000000000000000000000000000000000000000000000000000000000000000000000000010101010101010101010101010101010101010101010101010101010101010101010101010000000000000000000000000000,
  0x10101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010100000000000000000000000000000000000000000000000000000000000000000000000001010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010000000000000000000000000000,
  0x0,
  0x1010101010101010101010101010101010101010101010101010100000000000000000000000000000000000101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010000000000000000000001010101010101010101010101010101010101010101010101010101010101010101010100000000000000000000010101010101010101010101010101010100000000000000000000010101010101010101010101010101010101010100000000,
  0x10101010101010101010100000000000101010101010101010101010101010000000001010101010101010101010101000000000101010101010101010101010100000000010101010101010101010101010101010100000000010101010101010100000001010101010101000001010101010101010101010101010101000000000101010101010100000001010101010101000000010101010101010101000000000101010101010101000000010101010101010000000101010101010101010100000001010100,
  0x1010101000101010100010101010001010101000101010100010101010001010100010101000101010001010101000101010001010100010101000101010100010101000101010001010100010101010100010101000101010001010100010101000101000101000101010001010001000101010101000101010001010100010101000101010001010001010001010100010100010100010101000101010001010100010101000101010001010001010001010100010100010100010101010001010001010001010001,
  0x10101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101000000000000000000000000000000000001010101010101010101010101010101010101010101010101010100000000000000000001010101010101010101010101010101010101010101010101010100000000000000000000010101010101010101010101010101010101010101010101010101000000000000000000000101010101010101010100000000,
  0x1010101010101010101010101010101010101010101010101010101010101010101010101010101010101010000000000000000000000000000000000010101010101010101010101010101010101010101010101010101010101010101010000000000000000000001010101010101010101010101010101010101010101010101010000000000000000000001010101010101010101010101010101010101010101010101010101010101010101010101000000000000000000000101010101010101010100000000,
  0x1010101010101010101010101010101010101010101010101010100000000000000000000000000000000000101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010000000000000000000001010101010101010101010101010101010101010101010101010101010101010101010100000000000000000000010101010101010101010101010101010100000000000000000000010101010101010101010101010101010101010100000000,
  0x0,
  0x1010101010101000000000001010101010101010101010101010101010101010000000001010101010101010101010101010101010000000001010101010101010101010101010101010000000001010101010000000001010101010101010101010100000001010101010101010100000001010101010000000001010101010101010101010100000001010101010101010101000000010101010100000000010101010101010101010101000000010101010101010101010000000101010100000001010101010100,
  0x10100010101010001010101000101010100010101010001010101010001010100010101000101010001010101010001010100010101000101010001010101010001010100010101000101010001010001010100010101000101010001010101000101000101000101010100010101010001010001010100010101000101010001010101000101000101000101010100010100010100010100010101000101010001010100010101010001010001010001010101000101000101000101000101000101000101010001,
  0x1010101010101010101010101010101010101010101000000000001010101010101010101010101000000000101010101010101010101010100000000010101010101010101010101010000000001010101010101010101010101000000000101010101010100000001010101010100000001010101010101010101010101000000000101010101010100000001010101010101000000010101010101010101010101010000000001010101010101000000010101010101010000000101010101010100000001010100,
  0x10101010101010101010101010101010000000000010101010101010101010101010100000000010101010101010101010101010000000001010101010101010101010101000000000101010101010101010101010100000000010101010101010100000001010101010101000001010101010101010101010100000000010101010101010100000001010101010101000000010101010101010101010101010101010000000001010101010101000000010101010101010000000101010101010100000001010100,
  0x10101010101010101010100000000000101010101010101010101010101010000000001010101010101010101010101000000000101010101010101010101010100000000010101010101010101010101010101010100000000010101010101010100000001010101010101000001010101010101010101010101010101000000000101010101010100000001010101010101000000010101010101010101000000000101010101010101000000010101010101010000000101010101010101010100000001010100,
  0x1010101010101000000000001010101010101010101010101010101010101010000000001010101010101010101010101010101010000000001010101010101010101010101010101010000000001010101010000000001010101010101010101010100000001010101010101010100000001010101010000000001010101010101010101010100000001010101010101010101000000010101010100000000010101010101010101010101000000010101010101010101010000000101010100000001010101010100,
  0x0,
  0x1010001010101010001010101010001010101010001010101010001000101010100010101010001010101000100010101010001010101000101010100010001010101000101010100010101010001000101010100010101010001010101000100010101000101010001000101010001010001000101010100010101010001010101000100010101000101010001000101010001010100010001010101000101010100010101010001000101010001010100010001010100010101000100010101000101010001000101,
  0x10101010100010101010001010101000101010100010101010001010101000101010001010100010101000101010100010101000101010001010100010101010001010100010101000101010001010101000101010001010100010101000101010001010001010001010100010101010001010101000101010001010100010101000101010001010001010001010100010100010100010101010001010100010101000101010001010100010100010100010101000101000101000101010001010001010001010001,
  0x1010101010001010101000101010100010101010001010101000101010100010101000101010001010100010101010001010100010101000101010001010101000101010001010100010101000101010100010101000101010001010100010101000101000101000101010001010001000101010100010101000101010001010100010101000101000101000101010001010001010001010101010001010100010101000101010001010100010100010100010101000101000101000101010001010001010001010001,
  0x1010101000101010100010101010001010101000101010100010101010001010100010101000101010001010101000101010001010100010101000101010100010101000101010001010100010101010100010101000101010001010100010101000101000101000101010001010001000101010101000101010001010100010101000101010001010001010001010100010100010100010101000101010001010100010101000101010001010001010001010100010100010100010101010001010001010001010001,
  0x10100010101010001010101000101010100010101010001010101010001010100010101000101010001010101010001010100010101000101010001010101010001010100010101000101010001010001010100010101000101010001010101000101000101000101010100010101010001010001010100010101000101010001010101000101000101000101010100010100010100010100010101000101010001010100010101010001010001010001010101000101000101000101000101000101000101010001,
  0x1010001010101010001010101010001010101010001010101010001000101010100010101010001010101000100010101010001010101000101010100010001010101000101010100010101010001000101010100010101010001010101000100010101000101010001000101010001010001000101010100010101010001010101000100010101000101010001000101010001010100010001010101000101010100010101010001000101010001010100010001010100010101000100010101000101010001000101,
  0x0]
/-- The packed vector `sepv x y`. -/
def sepL (x y : Fin 6) : ℕ := SEPL.getD (6 * x.1 + y.1) 0
lemma sepL_eq : ∀ x y : Fin 6, sepL x y = pk 202 (sepv x y) := by decide +kernel

/-- Weight number `i` of the graph with code `g`: hexadecimal digits. -/
def wd (g i : ℕ) : ℕ := g / 16 ^ i % 16
/-- The graph with code `g`: digits 0-5 join the first internal vertex to `A, …, E, O`, digits 6-11 the second one, digit 12 joins the two. -/
def gr (g : ℕ) : Graph (Fin 6) := tree (fun l => wd g l.1) (fun l => wd g (6 + l.1)) (wd g 12)

/-- Packed cost of one internal vertex. -/
def rowP (g o : ℕ) (x : Fin 6) : ℕ :=
  wd g o * sepL x 0 + wd g (o + 1) * sepL x 1 + wd g (o + 2) * sepL x 2 + wd g (o + 3) * sepL x 3 + wd g (o + 4) * sepL x 4
    + wd g (o + 5) * sepL x 5
/-- Packed cost, for all partitions, of putting the internal vertices to the blocks of `x` and `y`. -/
def cP (g : ℕ) (x y : Fin 6) : ℕ := rowP g 0 x + rowP g 6 y + wd g 12 * sepL x y

lemma cP_eq (g : ℕ) (x y : Fin 6) :
    cP g x y = pk 202 (fun k => costT (fun l : Fin 6 => wd g l.1) (fun l => wd g (6 + l.1)) (wd g 12) (nm k) x y) := by
  unfold cP rowP
  simp only [sepL_eq, pk_mul, pk_add]
  refine pk_congr _ _ _ fun k _ => ?_
  simp only [costT, sepv, Fin.sum_univ_six]
  rfl

/-- `128` in every place. -/
def HI : ℕ := 0x80808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080
lemma HI_eq : HI = pk 202 (fun _ => 128) := by decide +kernel
/-- The six regions. -/
def xs : List (Fin 6) := [0, 1, 2, 3, 4, 5]
lemma mem_xs : ∀ x : Fin 6, x ∈ xs := by decide
/-- Bitwise or over a list. -/
def orL (l : List (Fin 6)) (F : Fin 6 → ℕ) : ℕ := l.foldr (fun x a => F x ||| a) 0
lemma orL_bit (l : List (Fin 6)) (F : Fin 6 → ℕ) (i : ℕ) (h : (orL l F).testBit i = true) : ∃ x, (F x).testBit i = true := by
  induction l with
  | nil => simp [orL] at h
  | cons x l ih =>
    simp only [orL, List.foldr_cons, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨x, h⟩
    · exact ih h

/-- Total weight. -/
def wsum (g : ℕ) : ℕ := wd g 0 + wd g 1 + wd g 2 + wd g 3 + wd g 4 + wd g 5 + (wd g 6 + wd g 7 + wd g 8 + wd g 9 + wd g 10 + wd g 11) + wd g 12

/-- `v` is the packed vector of all 202 multiway cuts of the graph `g`: all 36 assignments cost at least `v`, and for every partition one of them costs at most `v`. -/
def chk (g v : ℕ) : Bool :=
  decide (wsum g ≤ 127) && ((v &&& HI) == 0) && decide (v < 256 ^ 202) &&
  (xs.all fun x => xs.all fun y => ((cP g x y + HI - v) &&& HI) == HI) &&
  ((orL xs fun x => orL xs fun y => (v + HI - cP g x y) &&& HI) == HI)

lemma dg_HI (k : ℕ) (hk : k < 202) : dg HI k = 128 := by
  rw [HI_eq]; exact dg_pk 202 _ (fun _ _ => by norm_num) k hk
lemma HI_bit (k : ℕ) (hk : k < 202) : HI.testBit (8 * k + 7) = true := by
  rw [← testBit_dg _ _ _ (by norm_num), dg_HI k hk]; decide

theorem chk_S (g v : ℕ) (h : chk g v = true) (k : ℕ) (hk : k < 202) : S (gr g) (part k) = (dg v k : ℝ) := by
  simp only [chk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  set c : Fin 6 → Fin 6 → ℕ → ℕ :=
    fun x y k => costT (fun l : Fin 6 => wd g l.1) (fun l => wd g (6 + l.1)) (wd g 12) (nm k) x y with hc
  have hcb : ∀ x y k, c x y k ≤ 127 := by
    intro x y k
    refine le_trans ?_ h1
    have hi : ∀ (a : ℕ) (p : Prop) [Decidable p], a * (if p then 0 else 1) ≤ a := by
      intro a p _; split_ifs <;> simp
    simp only [hc, costT, Fin.sum_univ_six, wsum]
    gcongr <;> exact hi _ _
  have hvb : ∀ k < 202, dg v k < 128 := by
    intro k hk
    by_contra hh
    have e1 : (v &&& HI).testBit (8 * k + 7) = true := by
      rw [Nat.testBit_and, HI_bit k hk, ← testBit_dg _ _ _ (by norm_num), testBit_seven (dg v k) (Nat.mod_lt _ (by norm_num))]
      simpa using hh
    rw [h2] at e1; simp at e1
  have hv : v = pk 202 (dg v) := by rw [pk_dg, Nat.mod_eq_of_lt h3]
  apply S_tree
  · intro x y
    have e1 := h4 x (mem_xs x) y (mem_xs y)
    have e2 : cP g x y + HI - v = pk 202 (fun k => c x y k + 128 - dg v k) := by
      have : pk 202 (fun k => c x y k + 128 - dg v k) + v = cP g x y + HI := by
        conv_lhs => rw [hv]
        rw [cP_eq, HI_eq, pk_add, pk_add]
        refine pk_congr _ _ _ fun k hk => ?_
        have := hvb k hk
        have e3 : dg (pk 202 (dg v)) k = dg v k := by rw [← hv]
        simp only [hc, e3]; omega
      omega
    have e3 : ((cP g x y + HI - v) &&& HI).testBit (8 * k + 7) = true := by rw [e1, HI_bit k hk]
    rw [Nat.testBit_and, Bool.and_eq_true] at e3
    have e4 := e3.1
    rw [← testBit_dg _ _ _ (by norm_num), e2, dg_pk 202 _ (fun k hk => by have := hcb x y k; have := hvb k hk; omega) k hk,
      testBit_seven _ (by have := hcb x y k; omega), decide_eq_true_eq] at e4
    show dg v k ≤ c x y k
    omega
  · have e1 : (orL xs fun x => orL xs fun y => (v + HI - cP g x y) &&& HI).testBit (8 * k + 7) = true := by rw [h5, HI_bit k hk]
    obtain ⟨x, e1⟩ := orL_bit _ _ _ e1
    obtain ⟨y, e1⟩ := orL_bit _ _ _ e1
    refine ⟨x, y, ?_⟩
    have l1 : dg v k ≤ c x y k := by
      have e1 := h4 x (mem_xs x) y (mem_xs y)
      have e2 : cP g x y + HI - v = pk 202 (fun k => c x y k + 128 - dg v k) := by
        have : pk 202 (fun k => c x y k + 128 - dg v k) + v = cP g x y + HI := by
          conv_lhs => rw [hv]
          rw [cP_eq, HI_eq, pk_add, pk_add]
          refine pk_congr _ _ _ fun k hk => ?_
          have := hvb k hk
          have e3 : dg (pk 202 (dg v)) k = dg v k := by rw [← hv]
          simp only [hc, e3]; omega
        omega
      have e3 : ((cP g x y + HI - v) &&& HI).testBit (8 * k + 7) = true := by rw [e1, HI_bit k hk]
      rw [Nat.testBit_and, Bool.and_eq_true] at e3
      have e4 := e3.1
      rw [← testBit_dg _ _ _ (by norm_num), e2, dg_pk 202 _ (fun k hk => by have := hcb x y k; have := hvb k hk; omega) k hk,
        testBit_seven _ (by have := hcb x y k; omega), decide_eq_true_eq] at e4
      omega
    have e2 : v + HI - cP g x y = pk 202 (fun k => dg v k + 128 - c x y k) := by
      have : pk 202 (fun k => dg v k + 128 - c x y k) + cP g x y = v + HI := by
        conv_rhs => rw [hv]
        rw [cP_eq, HI_eq, pk_add, pk_add]
        refine pk_congr _ _ _ fun k hk => ?_
        have := hcb x y k
        have e3 : dg (pk 202 (dg v)) k = dg v k := by rw [← hv]
        simp only [hc] at this ⊢; omega
      omega
    rw [Nat.testBit_and, Bool.and_eq_true] at e1
    have e4 := e1.1
    rw [← testBit_dg _ _ _ (by norm_num), e2, dg_pk 202 _ (fun k hk => by have := hvb k hk; omega) k hk,
      testBit_seven _ (by have := hvb k hk; omega), decide_eq_true_eq] at e4
    show c x y k = dg v k
    omega

/-! ### Independence modulo 2 -/

/-- Sum modulo 2 of the vectors selected by the bits of `r`. -/
def xr : List ℕ → ℕ → ℕ
  | [], _ => 0
  | v :: vs, r => (r % 2 * v) ^^^ xr vs (r / 2)

/-- `1` in the first 201 places. -/
def LO : ℕ := 0x10101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101
lemma LO_eq : LO = pk 201 (fun _ => 1) := by decide +kernel

/-- The combinations `ns` of the vectors `vs` are, modulo 2 and on the first 201 places, the unit vectors. -/
def inv (vs : List ℕ) : List ℕ → ℕ → Bool
  | [], _ => true
  | n :: ns, i => ((xr vs n &&& LO) == 256 ^ i) && inv vs ns (i + 1)

lemma inv_spec (vs : List ℕ) : ∀ (ns : List ℕ) (i : ℕ), inv vs ns i = true → ∀ j < ns.length,
    xr vs (ns.getD j 0) &&& LO = 256 ^ (i + j) := by
  intro ns
  induction ns with
  | nil => intro i _ j hj; simp at hj
  | cons n ns ih =>
    intro i h j hj
    simp only [inv, Bool.and_eq_true, beq_iff_eq] at h
    cases j with
    | zero => simpa using h.1
    | succ j =>
      have := ih (i + 1) h.2 j (by simpa using hj)
      rw [List.getD_cons_succ, this]; congr 1; omega

/-- A bit as a number modulo 2. -/
def bz (b : Bool) : ZMod 2 := if b then 1 else 0
lemma bz_xor : ∀ a b : Bool, bz (a ^^ b) = bz a + bz b := by decide

lemma xr_bit (q : ℕ) : ∀ (vs : List ℕ) (r : ℕ), bz ((xr vs r).testBit q)
    = ∑ j ∈ range vs.length, bz (r.testBit j) * bz ((vs.getD j 0).testBit q) := by
  intro vs
  induction vs with
  | nil => intro r; simp [xr, bz]
  | cons v vs ih =>
    intro r
    simp only [xr, Nat.testBit_xor, bz_xor, List.length_cons]
    rw [sum_range_succ', ih, add_comm]
    congr 1
    · exact sum_congr rfl fun j _ => by rw [Nat.testBit_add_one, List.getD_cons_succ]
    rcases Nat.mod_two_eq_zero_or_one r with h | h
    · simp [h, bz, Nat.testBit_zero]
    · simp [h, bz, Nat.testBit_zero]

lemma dg_mod_two (v k : ℕ) : ((dg v k : ℕ) : ZMod 2) = bz (v.testBit (8 * k)) := by
  have h1 := testBit_dg v k 0 (by norm_num)
  rw [add_zero, Nat.testBit_zero] at h1
  rw [← h1, ← ZMod.natCast_mod]
  rcases Nat.mod_two_eq_zero_or_one (dg v k) with h | h <;> simp [h, bz]

/-- The 201 vectors are linearly independent on the first 201 places. -/
theorem indep (vs ns : List ℕ) (hv : vs.length = 201) (hn : ns.length = 201) (h : inv vs ns 0 = true)
    (ψ : ℕ → ℝ) (hψ : ∀ j < 201, ∑ k ∈ range 201, ψ k * (dg (vs.getD j 0) k : ℝ) = 0) : ∀ k < 201, ψ k = 0 := by
  let M : Matrix (Fin 201) (Fin 201) ℤ := fun j k => (dg (vs.getD j.1 0) k.1 : ℤ)
  let N : Matrix (Fin 201) (Fin 201) (ZMod 2) := fun i j => bz ((ns.getD i.1 0).testBit j.1)
  have h1 : N * M.map (Int.castRingHom (ZMod 2)) = 1 := by
    ext i k
    rw [Matrix.mul_apply]
    have e1 : ∀ j : Fin 201, N i j * M.map (Int.castRingHom (ZMod 2)) j k
        = bz ((ns.getD i.1 0).testBit j.1) * bz ((vs.getD j.1 0).testBit (8 * k.1)) := by
      intro j
      show bz _ * (((dg (vs.getD j.1 0) k.1 : ℕ) : ℤ) : ZMod 2) = _
      rw [Int.cast_natCast, dg_mod_two]
    have e0 := xr_bit (8 * k.1) vs (ns.getD i.1 0)
    rw [hv] at e0
    rw [sum_congr rfl fun j _ => e1 j,
      Fin.sum_univ_eq_sum_range (fun j => bz ((ns.getD i.1 0).testBit j) * bz ((vs.getD j 0).testBit (8 * k.1))) 201, ← e0]
    have e2 := inv_spec vs ns 0 h i.1 (by rw [hn]; exact i.2)
    have e3 : LO.testBit (8 * k.1) = true := by
      have := testBit_dg LO k.1 0 (by norm_num)
      rw [add_zero] at this
      rw [← this, LO_eq, dg_pk 201 _ (fun _ _ => by norm_num) k.1 k.2]; decide
    have e4 : (xr vs (ns.getD i.1 0)).testBit (8 * k.1) = (256 ^ i.1).testBit (8 * k.1) := by
      rw [zero_add] at e2
      rw [← e2, Nat.testBit_and, e3, Bool.and_true]
    rw [e4, show (256 : ℕ) ^ i.1 = 2 ^ (8 * i.1) by rw [pow_mul]; norm_num, Nat.testBit_two_pow, Matrix.one_apply]
    by_cases hik : i = k
    · subst hik; simp [bz]
    · rw [if_neg hik, decide_eq_false (fun hh => hik (Fin.ext (by omega)))]; rfl
  have h2 : M.det ≠ 0 := by
    intro h0
    have h3 := congrArg Matrix.det h1
    rw [Matrix.det_mul, Matrix.det_one] at h3
    have h4 : (M.map (Int.castRingHom (ZMod 2))).det = 0 := by
      have := (Int.castRingHom (ZMod 2)).map_det M
      rw [h0, map_zero] at this
      exact this.symm
    rw [h4, mul_zero] at h3
    exact zero_ne_one h3
  have h3 : (M.map (Int.castRingHom ℝ)).det ≠ 0 := by
    have := (Int.castRingHom ℝ).map_det M
    intro h0
    have h4 : (Int.castRingHom ℝ) M.det = 0 := this.trans h0
    exact h2 (by simpa using h4)
  have h4 := Matrix.eq_zero_of_mulVec_eq_zero h3 (v := fun k => ψ k.1) (by
    funext j
    show ∑ k : Fin 201, M.map (Int.castRingHom ℝ) j k * ψ k.1 = 0
    rw [← hψ j.1 j.2, ← Fin.sum_univ_eq_sum_range (fun k => ψ k * (dg (vs.getD j.1 0) k : ℝ)) 201]
    refine sum_congr rfl fun k _ => ?_
    show (((dg (vs.getD j.1 0) k.1 : ℕ) : ℤ) : ℝ) * ψ k.1 = _
    rw [Int.cast_natCast]; ring)
  exact fun k hk => congrFun h4 ⟨k, hk⟩

/-! ### Entropy inequalities as lists of terms -/

/-- The partition `X | complement of X`; its coordinate is the entropy `S(X)`. -/
abbrev cutPart (X : Finset (Fin 6)) : Setoid (Fin 6) := Setoid.ker fun i => decide (i ∈ X)

open scoped Classical in
/-- The functional `∑ c S(X)` over the list of the pairs `(c, X)`. -/
noncomputable def ofTerms (I : List (ℤ × Finset (Fin 6))) : Setoid (Fin 6) → ℝ :=
  fun π => (I.map fun q => if π = cutPart q.2 then (q.1 : ℝ) else 0).sum

lemma dot_ofTerms (I : List (ℤ × Finset (Fin 6))) (x : Setoid (Fin 6) → ℝ) :
    dot (ofTerms I) x = (I.map fun q => (q.1 : ℝ) * x (cutPart q.2)).sum := by
  classical
  induction I with
  | nil => simp [dot, ofTerms]
  | cons q I ih =>
    rw [List.map_cons, List.sum_cons, ← ih]
    simp only [dot, ofTerms, List.map_cons, List.sum_cons, add_mul, sum_add_distrib, ite_mul, zero_mul]
    simp

lemma entropic_ofTerms (I : List (ℤ × Finset (Fin 6))) (h : ∀ q ∈ I, ∃ i j : Fin 6, i ∈ q.2 ∧ j ∉ q.2) : Entropic (ofTerms I) := by
  classical
  intro π hπ
  obtain ⟨y, hy, hy0⟩ := List.exists_mem_ne_zero_of_sum_ne_zero hπ
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hy
  by_cases hh : π = cutPart q.2
  · subst hh
    obtain ⟨i, j, hi, hj⟩ := h q hq
    refine ⟨i, j, ?_, fun k => ?_⟩
    · rw [Setoid.ker_def]; simp [hi, hj]
    · rw [Setoid.ker_def, Setoid.ker_def]
      by_cases hk : k ∈ q.2 <;> simp [hk, hi, hj]
  · rw [if_neg hh] at hy0; exact absurd rfl hy0

/-- `J` lists the numbers of the partitions of the terms `I`. -/
def aligned (I : List (ℤ × Finset (Fin 6))) (J : List ℕ) : Prop :=
  I.length = J.length ∧ ∀ p ∈ I.zip J, p.2 < 202 ∧ ∀ a b : Fin 6, (decide (a ∈ p.1.2) = decide (b ∈ p.1.2)) ↔ nm p.2 a = nm p.2 b
instance (I : List (ℤ × Finset (Fin 6))) (J : List ℕ) : Decidable (aligned I J) := by unfold aligned; infer_instance

/-- Value of the inequality on a packed vector. -/
def val (I : List (ℤ × Finset (Fin 6))) (J : List ℕ) (v : ℕ) : ℤ := ((I.zip J).map fun p => p.1.1 * (dg v p.2 : ℤ)).sum
/-- Coefficient at partition `j`. -/
def coef (I : List (ℤ × Finset (Fin 6))) (J : List ℕ) (j : ℕ) : ℤ := ((I.zip J).map fun p => if j = p.2 then p.1.1 else 0).sum

lemma map_zip_fst (I : List (ℤ × Finset (Fin 6))) (J : List ℕ) (h : I.length = J.length) (F : ℤ × Finset (Fin 6) → ℝ) :
    I.map F = (I.zip J).map fun p => F p.1 := by
  have h1 : (I.zip J).map Prod.fst = I := List.map_fst_zip (le_of_eq h)
  conv_lhs => rw [← h1]
  rw [List.map_map]; rfl

lemma aligned.part_eq {I : List (ℤ × Finset (Fin 6))} {J : List ℕ} (h : aligned I J) (p) (hp : p ∈ I.zip J) :
    cutPart p.1.2 = part p.2 := by
  ext a b; exact (h.2 p hp).2 a b

lemma dot_val {I : List (ℤ × Finset (Fin 6))} {J : List ℕ} (h : aligned I J) (g v : ℕ) (hc : chk g v = true) :
    dot (ofTerms I) (S (gr g)) = (val I J v : ℝ) := by
  rw [dot_ofTerms, map_zip_fst I J h.1 (fun q => (q.1 : ℝ) * S (gr g) (cutPart q.2)), val, Int.cast_list_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun p hp => ?_
  rw [h.part_eq p hp, chk_S g v hc _ (h.2 p hp).1]
  simp

lemma ofTerms_part {I : List (ℤ × Finset (Fin 6))} {J : List ℕ} (h : aligned I J) (j : ℕ) (hj : j < 202) :
    ofTerms I (part j) = (coef I J j : ℝ) := by
  classical
  unfold ofTerms
  rw [map_zip_fst I J h.1 (fun q => if part j = cutPart q.2 then (q.1 : ℝ) else 0), coef, Int.cast_list_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun p hp => ?_
  rw [h.part_eq p hp]
  by_cases hh : j = p.2
  · subst hh; simp
  · rw [if_neg fun h' => hh (nm_inj _ _ hj (h.2 p hp).1 h')]; simp [hh]

/-- All graphs of the list have the vectors `vs` and saturate the inequality. -/
def tightAll (I : List (ℤ × Finset (Fin 6))) (J : List ℕ) (gs vs : List ℕ) : Bool :=
  (gs.zip vs).all fun p => chk p.1 p.2 && decide (val I J p.2 = 0)

/-- **The certificate proves the facet.** -/
theorem good_of_cert (I : List (ℤ × Finset (Fin 6))) (J gs vs ns : List ℕ) (g0 v0 : ℕ)
    (hvalid : ∀ G : Graph (Fin 6), 0 ≤ dot (ofTerms I) (S G)) (hJ : aligned I J)
    (hg : gs.length = 201) (hv : vs.length = 201) (hn : ns.length = 201)
    (ht : tightAll I J gs vs = true) (hi : inv vs ns 0 = true)
    (hp : chk g0 v0 = true ∧ 0 < val I J v0)
    (hb : ∀ i j : Fin 6, (I.map fun q => q.1 * (if decide (i ∈ q.2) = decide (j ∈ q.2) then 0 else 1)).sum = 0)
    (h5 : ((range 202).filter fun j => coef I J j ≠ 0).card ≥ 5) (hl : coef I J 201 ≠ 0) : Good (ofTerms I) where
  valid := hvalid
  pos := ⟨gr g0, by rw [dot_val hJ g0 v0 hp.1]; exact_mod_cast hp.2⟩
  rigid φ hφ := by
    have hl' : ofTerms I (part 201) ≠ 0 := by rw [ofTerms_part hJ 201 (by norm_num)]; exact_mod_cast hl
    refine ⟨φ (part 201) / ofTerms I (part 201), ?_⟩
    set c := φ (part 201) / ofTerms I (part 201) with hc
    have h1 := indep vs ns hv hn hi (fun k => φ (part k) - c * ofTerms I (part k)) (by
      intro j hj
      have h2 : (gs.getD j 0, vs.getD j 0) ∈ gs.zip vs := by
        rw [List.getD_eq_getElem _ _ (by omega : j < gs.length), List.getD_eq_getElem _ _ (by omega : j < vs.length)]
        exact List.mem_iff_getElem.2 ⟨j, by rw [List.length_zip]; omega, by rw [List.getElem_zip]⟩
      have h3 := List.all_eq_true.1 ht _ h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h3
      have h4 : dot (ofTerms I) (S (gr (gs.getD j 0))) = 0 := by rw [dot_val hJ _ _ h3.1, h3.2]; simp
      have h5 := hφ _ h4
      rw [dot_eq_list] at h4 h5
      have h6 : ∀ ψ : Setoid (Fin 6) → ℝ, ∑ k ∈ range 202, ψ (part k) * S (gr (gs.getD j 0)) (part k)
          = ∑ k ∈ range 201, ψ (part k) * (dg (vs.getD j 0) k : ℝ) + ψ (part 201) * (dg (vs.getD j 0) 201 : ℝ) := by
        intro ψ
        rw [sum_congr rfl fun k hk => by rw [chk_S _ _ h3.1 k (mem_range.1 hk)], sum_range_succ]
      rw [h6] at h4 h5
      have h7 : φ (part 201) = c * ofTerms I (part 201) := by rw [hc]; field_simp
      simp only [sub_mul, sum_sub_distrib, mul_assoc]
      rw [← mul_sum, eq_neg_of_add_eq_zero_left h4, eq_neg_of_add_eq_zero_left h5, h7]
      ring)
    intro π hπ
    obtain ⟨k, hk, rfl⟩ := part_complete π hπ
    by_cases hk1 : k = 201
    · subst hk1; rw [hc]; field_simp
    · exact sub_eq_zero.1 (h1 k (by omega))
  bal i j := by
    rw [dot_ofTerms]
    have h1 := hb i j
    have h2 := congrArg (Int.cast (R := ℝ)) h1
    rw [Int.cast_list_sum, List.map_map, Int.cast_zero] at h2
    rw [← h2]
    congr 1
    refine List.map_congr_left fun q _ => ?_
    rw [S_bell]
    have h3 : cutPart q.2 i j ↔ decide (i ∈ q.2) = decide (j ∈ q.2) := Iff.rfl
    by_cases hh : decide (i ∈ q.2) = decide (j ∈ q.2)
    · simp only [comp, if_pos hh, if_pos (h3.2 hh)]; simp
    · simp only [comp, if_neg hh, if_neg (fun h => hh (h3.1 h))]; simp
  five := by
    classical
    refine ⟨((range 202).filter fun j => coef I J j ≠ 0).image part, ?_, ?_⟩
    · rw [card_image_of_injOn]
      · exact h5
      · intro a ha b hb h
        exact nm_inj a b (mem_range.1 (mem_filter.1 ha).1) (mem_range.1 (mem_filter.1 hb).1) h
    · intro π hπ
      obtain ⟨j, hj, rfl⟩ := mem_image.1 hπ
      obtain ⟨h1, h2⟩ := mem_filter.1 hj
      have h3 : ofTerms I (part j) ≠ 0 := by rw [ofTerms_part hJ j (mem_range.1 h1)]; exact_mod_cast h2
      refine ⟨fun h => ?_, h3⟩
      rw [h] at h3
      obtain ⟨y, hy, hy0⟩ := List.exists_mem_ne_zero_of_sum_ne_zero h3
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hy
      by_cases hh : (⊤ : Setoid (Fin 6)) = cutPart p.2
      · -- a term with the trivial partition would be in the list, but the list has no trivial partition
        have h4 : p ∈ (I.zip J).map Prod.fst := by rw [List.map_fst_zip (le_of_eq hJ.1)]; exact hp
        obtain ⟨p', hp', rfl⟩ := List.mem_map.1 h4
        have h5 := hJ.part_eq p' hp'
        have h6 : ∀ k < 202, ¬ (nm k 0 = nm k 1 ∧ nm k 0 = nm k 2 ∧ nm k 0 = nm k 3 ∧ nm k 0 = nm k 4 ∧ nm k 0 = nm k 5) := by
          decide +kernel
        refine h6 _ (hJ.2 p' hp').1 ?_
        have h7 : part p'.2 = ⊤ := h5.symm.trans hh.symm
        have h8 : ∀ a b, part p'.2 a b := by rw [h7]; exact fun _ _ => trivial
        exact ⟨h8 0 1, h8 0 2, h8 0 3, h8 0 4, h8 0 5⟩
      · rw [if_neg hh] at hy0; exact hy0 rfl

/-! ### Contraction maps between sets of cuts -/

/-- Entry `n` of a table with `w` bits per entry. -/
def tab (T w n : ℕ) : ℕ := T >>> (w * n) % 2 ^ w
/-- Number of the ones among the first `n` bits. -/
def popc : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, y => popc n y + y / 2 ^ n % 2
/-- Neighbouring cells: the change of one left bit `a` changes at most `α a` right bits. -/
def mapchk (m R T w : ℕ) (α : List ℕ) : Bool :=
  (List.range (2 ^ m)).all fun n => (List.range m).all fun a => decide (popc R (tab T w n ^^^ tab T w (n ^^^ 2 ^ a)) ≤ α.getD a 0)

lemma popc_eq (R y y' : ℕ) : popc R (y ^^^ y') = ∑ r : Fin R, if y.testBit r.1 = y'.testBit r.1 then 0 else 1 := by
  induction R with
  | zero => rfl
  | succ R ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [popc, Fin.val_castSucc, Fin.val_last, ← ih]
    congr 1
    have h1 := Nat.testBit_xor y y' R
    rw [Nat.testBit_eq_decide_div_mod_eq] at h1
    rcases Nat.mod_two_eq_zero_or_one ((y ^^^ y') / 2 ^ R) with h | h <;> rw [h] at h1 ⊢
    · have h2 : y.testBit R = y'.testBit R := by
        revert h1; cases y.testBit R <;> cases y'.testBit R <;> decide
      rw [if_pos h2]
    · have h2 : y.testBit R ≠ y'.testBit R := by
        revert h1; cases y.testBit R <;> cases y'.testBit R <;> decide
      rw [if_neg h2]

lemma ofBits_update {m : ℕ} (x : Fin m → Bool) (a : Fin m) (k : Bool) (h : x a ≠ k) :
    Nat.ofBits (update x a k) = Nat.ofBits x ^^^ 2 ^ a.1 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, Nat.testBit_two_pow]
  by_cases hi : i < m
  · rw [Nat.testBit_ofBits_lt _ _ hi, Nat.testBit_ofBits_lt _ _ hi]
    by_cases hia : (⟨i, hi⟩ : Fin m) = a
    · subst hia
      rw [update_self]
      cases k <;> cases hx : x ⟨i, hi⟩ <;> simp_all
    · rw [update_of_ne hia, decide_eq_false fun hh => hia (Fin.ext hh.symm), Bool.xor_false]
  · rw [Nat.testBit_ofBits_ge _ _ (by omega), Nat.testBit_ofBits_ge _ _ (by omega), decide_eq_false (by omega)]
    rfl

/-- The left terms `α l S(A l)` dominate the right terms `S(B r)` if the table is a contraction map. -/
theorem valid_of_map {m R : ℕ} (A : Fin m → Finset (Fin 6)) (α : List ℕ) (B : Fin R → Finset (Fin 6)) (T w : ℕ)
    (hb : ∀ (i : Fin 6) (r : Fin R), (tab T w (Nat.ofBits fun l => decide (i ∈ A l))).testBit r.1 = decide (i ∈ B r))
    (hc : mapchk m R T w α = true) (G : Graph (Fin 6)) :
    ∑ r, S G (cutPart (B r)) ≤ ∑ l, (α.getD l.1 0 : ℝ) * S G (cutPart (A l)) := by
  have h := contraction (fun l i => decide (i ∈ A l)) (fun r i => decide (i ∈ B r)) (fun l => α.getD l.1 0) (fun _ => 1)
    (fun x r => (tab T w (Nat.ofBits x)).testBit r.1) hb (by
      intro x a k
      simp only [one_mul]
      by_cases h : x a = k
      · subst h; rw [update_eq_self]; simp
      · rw [ofBits_update x a k h, ← popc_eq]
        have h1 := List.all_eq_true.1 hc _ (List.mem_range.2 (Nat.ofBits_lt_two_pow x))
        have h2 := List.all_eq_true.1 h1 _ (List.mem_range.2 a.2)
        exact of_decide_eq_true h2) G
  simpa using h

/-- The entropy of the region `X` in the graph `G`: the least weight of a cut that separates `X` from the other regions. -/
noncomputable abbrev ent (G : Graph (Fin 6)) (X : Finset (Fin 6)) : ℝ := S G (cutPart X)

end QGMe
