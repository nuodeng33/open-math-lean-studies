module

public import LogRank.SquareDeep

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast

open Equiv Finset Matrix Jet Compression
open scoped Classical ComplexConjugate

variable {N n : ℕ}

/-- A positive finite rule reproducing the factorial moments through order N. -/
def radial (N n : ℕ) (j : Fin (N+1)) : ℝ := (n.factorial : ℝ) * n.choose j.val

def jump (N : ℕ) : Matrix (Fin (N+1)) (Fin (N+1)) ℝ :=
  Matrix.of fun a j => Real.sqrt (a.val + 1) *
    ((if j = a then 1 else 0) + (if j.val = a.val+1 then 1 else 0))

theorem jump_row (h : n < N) (a : Fin (N+1)) :
    (jump N *ᵥ radial N n) a =
      Real.sqrt (a.val+1) * ((n.factorial:ℝ) * (n+1).choose (a.val+1)) := by
  have he : (∑ j : Fin (N+1), if j.val = a.val+1 then radial N n j else 0) =
      (n.factorial:ℝ) * n.choose (a.val+1) := by
    by_cases ha : a.val+1 < N+1
    · let b : Fin (N+1) := ⟨a.val+1,ha⟩
      simp only [show ∀ j : Fin (N+1), j.val = a.val+1 ↔ j = b from
        fun j => ⟨fun h => Fin.ext h,fun h => by rw [h]⟩, sum_ite_eq',mem_univ,ite_true]
      rfl
    simp [show ∀ j : Fin (N+1), j.val ≠ a.val+1 from fun j => by omega,
      Nat.choose_eq_zero_of_lt (show n < a.val+1 by omega)]
  simp only [mulVec,dotProduct,jump,of_apply,mul_assoc,add_mul,ite_mul,one_mul,zero_mul,
    ← mul_sum,sum_add_distrib,sum_ite_eq',mem_univ,ite_true,he]
  rw [Nat.choose_succ_succ,Nat.cast_add,radial]
  simp only [Nat.succ_eq_add_one]
  ring

theorem jump_column (v : Fin (N+1) → ℝ) (j : Fin (N+1)) :
    ((jump N)ᵀ *ᵥ v) j =
      Real.sqrt (j.val+1) * v j +
        ∑ a : Fin (N+1), if j.val = a.val+1 then Real.sqrt (a.val+1) * v a else 0 := by
  simp only [mulVec,dotProduct,transpose_apply,jump,of_apply,mul_assoc,add_mul,ite_mul,one_mul,
    zero_mul,mul_add,mul_ite,mul_zero,sum_add_distrib,sum_ite_eq,mem_univ,ite_true]

theorem jump_next (h : n < N) :
    ((jump N)ᵀ * jump N) *ᵥ radial N n = radial N (n+1) := by
  have he (a : Fin (N+1)) :
      Real.sqrt (a.val+1) * (jump N *ᵥ radial N n) a =
        ((n+1).factorial:ℝ) * n.choose a.val := by
    rw [jump_row h,← mul_assoc,← sq, Real.sq_sqrt (by positivity),Nat.factorial_succ,
      Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    have hh : ((n:ℝ)+1) * (n.choose a.val : ℝ) =
        ((n+1).choose (a.val+1) : ℝ)*(a.val+1) := by
      exact_mod_cast Nat.add_one_mul_choose_eq n a.val
    linear_combination -(n.factorial:ℝ) * hh
  ext j
  rw [← mulVec_mulVec,jump_column,he]
  simp only [he]
  cases j using Fin.cases with
  | zero => simp [radial]
  | succ i =>
    have hh (a : Fin (N+1)) : i.succ.val = a.val+1 ↔ a = i.castSucc := by
      simp [Fin.ext_iff,eq_comm]
    simp only [hh,sum_ite_eq',mem_univ,ite_true]
    rw [Fin.val_succ,Fin.val_castSucc,radial,Fin.val_succ,Nat.choose_succ_succ,Nat.cast_add]
    simp only [Nat.succ_eq_add_one]
    ring

theorem radius (N : ℕ) :
    ∃ d p : Fin (N+1) → ℝ, (∀ i, 0 ≤ d i) ∧ (∀ i, 0 ≤ p i) ∧
      ∀ n ≤ N, ∑ i, p i * d i ^ n = n.factorial := by
  have hp : ((jump N)ᵀ * jump N).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self (jump N)
  obtain ⟨O,d,hO,hO',hd,he⟩ := Angle.decompose hp
  have h (n : ℕ) (hn : n ≤ N) (i : Fin (N+1)) :
      (Oᵀ *ᵥ radial N n) i = O 0 i * d i ^ n := by
    induction n with
    | zero =>
      have hh (j : Fin (N+1)) : radial N 0 j = if j = 0 then 1 else 0 := by
        by_cases hj : j = 0
        · simp [radial,hj]
        simp [radial,hj,Nat.choose_eq_zero_of_lt
          (show 0 < j.val from Nat.pos_of_ne_zero (fun e => hj (Fin.ext e)))]
      simp [mulVec,dotProduct,hh,mul_ite]
    | succ n ih =>
      rw [← jump_next hn,mulVec_mulVec,he,BinaryGrowth.rebuild,← Matrix.mul_assoc,
        ← Matrix.mul_assoc,hO',Matrix.one_mul,← mulVec_mulVec,mulVec_diagonal,
        ih (by omega),pow_succ]
      ring
  refine ⟨d,fun i => O 0 i ^ 2,hd,fun _ => sq_nonneg _,?_⟩
  intro n hn
  have hh : (O *ᵥ Oᵀ *ᵥ radial N n) 0 = (n.factorial:ℝ) := by
    rw [mulVec_mulVec,hO,one_mulVec]
    simp [radial]
  rw [← hh,mulVec,dotProduct]
  exact sum_congr rfl fun i _ => by rw [h n hn]; ring

end LogRank.Square.Fast
