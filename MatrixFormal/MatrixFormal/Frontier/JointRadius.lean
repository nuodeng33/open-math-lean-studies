import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic

/-! Exact row-mass certificates for a family of nonnegative integer matrices.
Each generator has row sums bounded by the same positive integer D. A word
can attain D^length at a state only through full rows whose positive
successors all attain their respective remaining bound. This gives a finite
support automaton for extremality at that particular upper bound. -/
namespace JointRadius

open Finset
variable {ι α : Type*} [Fintype ι] [DecidableEq ι]
variable (A : α → Matrix ι ι ℕ) (D : ℕ)

def rowSum (a : α) (i : ι) := ∑ j, A a i j
def support (a : α) (s : Finset ι) : Finset ι :=
  Finset.univ.filter fun j => ∃ i ∈ s, 0 < A a i j

def wordMatrix : List α → Matrix ι ι ℕ
  | [] => 1
  | a :: w => A a * wordMatrix w

def mass : List α → ι → ℕ
  | [], _ => 1
  | a :: w, i => ∑ j, A a i j * mass w j

theorem mass_eq_rowsum (w : List α) (i : ι) :
    mass A w i = ∑ j, wordMatrix A w i j := by
  induction w generalizing i with
  | nil => simp [mass, wordMatrix, Matrix.one_apply]
  | cons a w ih =>
    simp only [mass, wordMatrix, Matrix.mul_apply]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [ih, Finset.mul_sum]

def reachable : List α → Finset ι → Finset ι
  | [], s => s
  | a :: w, s => reachable w (support A a s)

def safe : List α → Finset ι → Prop
  | [], _ => True
  | a :: w, s =>
    (∀ i ∈ s, rowSum A a i = D) ∧ safe w (support A a s)

variable {A D}

omit [DecidableEq ι] in
theorem mass_le (cap : ∀ a i, rowSum A a i ≤ D) (w : List α) (i : ι) :
    mass A w i ≤ D^w.length := by
  induction w generalizing i with
  | nil => simp [mass]
  | cons a w ih =>
    calc
      mass A (a :: w) i ≤ ∑ j, A a i j * D^w.length :=
        Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _ (ih j)
      _ = rowSum A a i * D^w.length := (Finset.sum_mul ..).symm
      _ ≤ D^(a::w).length := by
        rw [List.length_cons, pow_succ']
        exact Nat.mul_le_mul_right _ (cap a i)

omit [DecidableEq ι] in
private theorem full_step (hD : 0 < D) (cap : ∀ a i, rowSum A a i ≤ D)
    (a : α) (w : List α) (i : ι) :
    mass A (a::w) i = D^(w.length+1) ↔
    rowSum A a i = D ∧ ∀ j, 0 < A a i j → mass A w j = D^w.length := by
  have term_le j : A a i j * mass A w j ≤ A a i j * D^w.length :=
    Nat.mul_le_mul_left _ (mass_le cap w j)
  have sum_le : mass A (a::w) i ≤ rowSum A a i * D^w.length := by
    simpa only [mass, rowSum, Finset.sum_mul] using
      (Finset.sum_le_sum (s := Finset.univ) (fun j _ => term_le j))
  have p : 0 < D^w.length := pow_pos hD _
  constructor
  · intro h
    rw [pow_succ'] at h
    have hr : rowSum A a i = D := by
      apply le_antisymm (cap a i)
      exact (Nat.mul_le_mul_right_iff p).mp (h ▸ sum_le)
    refine ⟨hr, fun j hj => ?_⟩
    by_contra! bad
    have hlt : A a i j * mass A w j < A a i j * D^w.length :=
      Nat.mul_lt_mul_of_pos_left (lt_of_le_of_ne (mass_le cap w j) bad) hj
    have hs := Finset.sum_lt_sum (s := Finset.univ) (fun k _ => term_le k)
      ⟨j, Finset.mem_univ _, hlt⟩
    change (mass A (a::w) i) < _ at hs
    rw [← Finset.sum_mul] at hs
    change mass A (a::w) i < rowSum A a i * D^w.length at hs
    rw [h, hr] at hs
    exact (lt_irrefl _ hs).elim
  · rintro ⟨hr, h⟩
    rw [pow_succ']
    calc
     mass A (a :: w) i = ∑ j, A a i j * D ^ w.length := ?_
     _ = rowSum A a i * D ^ w.length := (Finset.sum_mul ..).symm
     _ = _ := by rw [hr]
    exact Finset.sum_congr rfl fun j _ => by
      by_cases hz : A a i j = 0
      · simp [hz]
      · rw [h j (Nat.pos_of_ne_zero hz)]

omit [DecidableEq ι] in
theorem safe_iff_mass (hD : 0 < D) (cap : ∀ a i, rowSum A a i ≤ D)
    (w : List α) (s : Finset ι) :
    safe A D w s ↔ ∀ i ∈ s, mass A w i = D^w.length := by
  induction w generalizing s with
  | nil => simp [safe, mass]
  | cons a w ih =>
    simp only [safe, List.length_cons, full_step hD cap, ih]
    constructor
    · rintro ⟨hrows, hs⟩ i hi
      exact ⟨hrows i hi, fun j hj => hs j (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, i, hi, hj⟩)⟩
    · intro h
      refine ⟨fun i hi => (h i hi).1, ?_⟩
      intro j hj
      obtain ⟨i, hi, hpos⟩ := (Finset.mem_filter.mp hj).2
      exact (h i hi).2 j hpos

omit [DecidableEq ι] in
theorem safe_append (v w : List α) (s : Finset ι) :
    safe A D (v ++ w) s ↔ safe A D v s ∧ safe A D w (reachable A v s) := by
  induction v generalizing s with
  | nil => simp [safe, reachable]
  | cons a v ih => simp [safe, reachable, ih, and_assoc]

omit [DecidableEq ι] in
theorem cycle_mass (hD : 0 < D) (cap : ∀ a i, rowSum A a i ≤ D)
    (w : List α) (s : Finset ι) (hw : safe A D w s) (hclose : reachable A w s = s)
    (k : ℕ) : ∀ i ∈ s, mass A ((List.replicate k w).flatten) i =
        D^((List.replicate k w).flatten.length) := by
  apply (safe_iff_mass hD cap _ _).mp
  induction k with
  | zero => trivial
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons, safe_append, hclose]
    exact ⟨hw, ih⟩

omit [DecidableEq ι] in
theorem reachable_append (u v : List α) (s : Finset ι) :
    reachable A (u++v) s = reachable A v (reachable A u s) := by
  induction u generalizing s with
  | nil => rfl
  | cons a u ih => exact ih (support A a s)

omit [DecidableEq ι] in
private theorem safe_reachable_nonempty (hD : 0 < D) (w : List α)
    (s : Finset ι) (hs : s.Nonempty) (hw : safe A D w s) :
    (reachable A w s).Nonempty := by
  induction w generalizing s with
  | nil => exact hs
  | cons a w ih =>
    apply ih _ _ hw.2
    obtain ⟨i, hi⟩ := hs
    have h : 0 < ∑ j, A a i j := by
      change 0 < rowSum A a i
      rw [hw.1 i hi]
      exact hD
    by_contra hsup
    have hzero : ∀ j, A a i j = 0 := by
      intro j
      by_contra hn
      exact hsup ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, hi, Nat.pos_of_ne_zero hn⟩⟩
    simp [hzero] at h

omit [DecidableEq ι] in
/-- One test length suffices at the row-sum cap. In the first alternative,
every repetition of the word realizes the full row mass by cycle_mass.
In the second, *all* blocks of this finite length lose at least one integer
unit. This does not assert finiteness below the row-sum cap. -/
theorem cycle_or_gap (hD : 0 < D) (cap : ∀ a i, rowSum A a i ≤ D) :
    (∃ (v : List α) (s : Finset ι), 0 < v.length ∧ v.length ≤ 2^Fintype.card ι ∧
      s.Nonempty ∧ safe A D v s ∧ reachable A v s = s) ∨
    ∀ (w : List α), w.length = 2^Fintype.card ι → ∀ i, mass A w i < D^w.length := by
  classical
  by_cases gap : ∀ (w : List α), w.length = 2^Fintype.card ι → ∀ i, mass A w i < D^w.length
  · exact Or.inr gap
  left
  push_neg at gap
  obtain ⟨w, hwlen, i, hi⟩ := gap
  have hw : safe A D w {i} := (safe_iff_mass hD cap ..).2
    (by simpa using le_antisymm (mass_le cap w i) hi)
  let atStep (k : Fin (w.length+1)) := reachable A (w.take k.val) {i}
  have hc : Fintype.card (Finset ι) < Fintype.card (Fin (w.length+1)) := by
    simp [hwlen]
  obtain ⟨j, k, hjk, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt atStep hc
  have ordered : ∃ j k : Fin (w.length+1), j.val < k.val ∧ atStep j = atStep k := by
    rcases lt_or_gt_of_ne hjk with h | h
    · exact ⟨j,k,h,heq⟩
    · exact ⟨k,j,h,heq.symm⟩
  obtain ⟨j,k,hjk,heq⟩ := ordered
  let u := w.take j.val
  let v := (w.drop j.val).take (k.val-j.val)
  have cut : w.take k.val = u ++ v := by
    dsimp [u, v]
    rw [← List.take_add, Nat.add_sub_of_le hjk.le]
  have hprefix : safe A D (w.take k.val) {i} :=
    (safe_append ..).1 ((List.take_append_drop k.val w).symm ▸ hw) |>.1
  rw [cut, safe_append] at hprefix
  have hlen : v.length = k.val - j.val := by
    simp only [v, List.length_take, List.length_drop]
    exact Nat.min_eq_left (by have := k.isLt; omega)
  refine ⟨v, atStep j, by omega, by have := k.isLt; omega,
    safe_reachable_nonempty hD u _ (Finset.singleton_nonempty _) hprefix.1,
    hprefix.2, ?_⟩
  change reachable A v (reachable A u {i}) = atStep j
  rw [← reachable_append, ← cut]
  exact heq.symm

#print axioms cycle_or_gap

omit [DecidableEq ι] in
theorem mass_append_le {B : ℕ} (v w : List α) (h : ∀ j, mass A w j ≤ B) (i : ι) :
    mass A (v++w) i ≤ mass A v i * B := by
  induction v generalizing i with
  | nil => simpa [mass] using h i
  | cons a v ih =>
    simp only [List.cons_append, mass, Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ => by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (ih j)

omit [DecidableEq ι] in
/-- Products of arbitrarily many certified blocks, including distinct blocks,
obey the product estimate. Thus the finite gap in cycle_or_gap propagates to
long words instead of just certifying a one-off deficit. -/
theorem blocks_bound {L B : ℕ} (block_bound : ∀ v : List α, v.length = L →
    ∀ i, mass A v i ≤ B) (ws : List (List α)) (lengths : ∀ v ∈ ws, v.length = L) :
    ∀ i, mass A ws.flatten i ≤ B^ws.length := by
  induction ws with
  | nil => simp [mass]
  | cons v vs ih =>
    intro i
    have tail := ih (fun w hw => lengths w (by simp [hw]))
    have start := block_bound v (lengths v (by simp)) i
    rw [List.flatten_cons, List.length_cons, pow_succ']
    exact (mass_append_le v vs.flatten tail i).trans (Nat.mul_le_mul_right _ start)

end JointRadius
