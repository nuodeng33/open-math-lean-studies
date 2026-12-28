module
public import Ch6Upper.SevenFlagRank45Data
public import Ch6Upper.SevenFlagJet45

@[expose] public section
namespace MF25.SevenFlag
open scoped Matrix
open Matrix

def flag44ColsMat : Matrix (Fin 45) (Fin 45) (ZMod 101) :=
  fun i j => (flag44Cols.getD j.val []).getD i.val 0

def flag44InvMat : Matrix (Fin 45) (Fin 45) (ZMod 101) :=
  fun i j => (flag44InvRows.getD i.val []).getD j.val 0

private theorem flag44Dot_sum {R : Type*} [CommRing R] {a b : List Nat}
    (ha : a.length = 45) (hb : b.length = 45) :
    ((flag44Dot a b : Nat) : R) = ∑ k : Fin 45, ((a.getD k.val 0 : Nat) : R) * ((b.getD k.val 0 : Nat) : R) := by
  unfold flag44Dot
  have hfold : ∀ (l : List Nat) (acc : Nat),
      ((l.foldl (· + ·) acc : Nat) : R) = (acc : R) + ((l.sum : Nat) : R) := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons x xs ih =>
      intro acc
      rw [List.foldl_cons, ih, List.sum_cons]
      push_cast; ring
  rw [hfold, Nat.cast_zero, zero_add]
  have hlen : (a.zipWith (· * ·) b).length = 45 := by simp [ha, hb]
  have hsum_range : ∀ (m : ℕ) (l : List Nat), l.length = m →
      ((l.sum : Nat) : R) = ∑ k : Fin m, ((l.getD k.val 0 : Nat) : R) := by
    intro m
    induction m with
    | zero =>
      intro l hl
      cases l with
      | nil => simp
      | cons _ _ => simp at hl
    | succ m ih =>
      intro l hl
      cases l with
      | nil => simp at hl
      | cons x xs =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
        rw [List.sum_cons, Nat.cast_add, ih xs hl, Fin.sum_univ_succ]
        simp [List.getD]
  rw [hsum_range 45 _ hlen]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk_a : k.val < a.length := by rw [ha]; exact k.isLt
  have hk_b : k.val < b.length := by rw [hb]; exact k.isLt
  simp [List.getD, hk_a, hk_b, Nat.cast_mul]

/-- The literal modular row checks imply an actual matrix inverse, not a
numerical rank heuristic. -/
theorem flag44_inverse_sound (h : ∀ i : Fin 45, flag44CheckRow i.val = true) :
    flag44InvMat * flag44ColsMat = 1 := by
  ext i j
  have hi := h i
  unfold flag44CheckRow at hi
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hi
  have hj := hi.2 j.val (List.mem_range.mpr j.isLt)
  have hdot := flag44Dot_sum (R := ZMod 101) hi.1 hj.1
  rw [Matrix.mul_apply]
  have hsum : (∑ k : Fin 45, flag44InvMat i k * flag44ColsMat k j) =
      ((flag44Dot (flag44InvRows.getD i.val []) (flag44Cols.getD j.val []) : Nat) : ZMod 101) := by
    rw [hdot]; rfl
  rw [hsum, ←ZMod.natCast_mod, hj.2]
  by_cases heq : i=j
  · subst heq; simp
  · have hval : i.val ≠ j.val := fun h => heq (Fin.ext h)
    simp [heq,hval]

attribute [local irreducible] flag44Parts flag44Values flag44ColumnCalc flag44Cols flag44InvRows
set_option maxHeartbeats 700000

/-- Exact computed derivative columns + exact modular inverse produce the
actual characteristic-zero Jacobian nonvanishing of the printed chart. -/
theorem flag44_rank_of_checks
    (hc : ∀ j : Fin 45, flag44ColumnCalc flag44Seed j = flag44Cols.getD j.val [])
    (hi : ∀ i : Fin 45, flag44CheckRow i.val = true) :
    MvPolynomial.eval (fun k => (flag44Seed k : ℝ))
      (Ch6Upper.GenericFiniteFibers.jacobianMatrix flag44Formal).det ≠ 0 := by
  have hmat : flag44ColsMat = flag44JacMod flag44Seed := by
    ext i j
    have h := flag44ColumnCalc_sound flag44Seed i j
    rw [hc j] at h
    exact h
  have hinv := flag44_inverse_sound hi
  rw [hmat] at hinv
  apply flag44_real_jac_nonzero flag44Seed
  intro hz
  have h := congrArg Matrix.det hinv
  rw [Matrix.det_mul,hz,mul_zero,Matrix.det_one] at h
  have h01 : (0:ZMod 101) ≠ 1 := by decide +kernel
  exact h01 h

#print axioms flag44_inverse_sound
#print axioms flag44_rank_of_checks
end MF25.SevenFlag
