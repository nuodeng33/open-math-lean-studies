module

public import LogRank.ArcBandSpectral
public import LogRank.ArcBase

/-! Sharp cuts in weighted coordinates, with the identity beyond the last probe. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Arc

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression Sobolev
variable {Z : Type} [Fintype Z] {d N j m : ℕ}

def G (v : Coef Z d) (N j : ℕ) : Op Z d :=
  if j ≤ N then Sharp.cut (kernel v) (reg j) else 1

theorem G_end (v : Coef Z d) (h : N < j) : G v N j = 1 := ite_eq_right (not_le.mpr h)

theorem G_ortho (v : Coef Z d) (N j : ℕ) : PairBand.Ortho (G v N j) := by
  unfold G
  split
  · exact Sharp.ortho _ _
  exact ⟨transpose_one,Matrix.one_mul _⟩

theorem G_symm (v : Coef Z d) (N j : ℕ) : (G v N j)ᵀ = G v N j :=
  (G_ortho v N j).symm

theorem G_sq (v : Coef Z d) (N j : ℕ) : G v N j * G v N j = G v N j :=
  (G_ortho v N j).sq

theorem G_short (v : Coef Z d) (N j : ℕ) : Moment.Contractive (G v N j) :=
  (G_ortho v N j).short

theorem G_nested (v : Coef Z d) (N : ℕ) (h : j ≤ m) : G v N m * G v N j = G v N j := by
  by_cases hm : m ≤ N
  · rw [G,G,ite_eq_left hm,ite_eq_left (h.trans hm)]
    exact Sharp.nested _ (antitone_nat_of_succ_le reg_decr h)
  rw [G_end v (lt_of_not_ge hm),Matrix.one_mul]

theorem G_nested' (v : Coef Z d) (N : ℕ) (h : j ≤ m) : G v N j * G v N m = G v N j := by
  simpa only [transpose_mul,G_symm] using congrArg Matrix.transpose (G_nested v N h)

theorem G_res (v : Coef Z d) (N j : ℕ) :
    Cost (kernel v - G v N j * kernel v) (reg j) := by
  by_cases h : j ≤ N
  · rw [G,ite_eq_left h]
    exact Sharp.residual _ (reg_pos _)
  rw [G_end v (lt_of_not_ge h),Matrix.one_mul,sub_self]
  intro x
  rw [zero_mulVec,en,dotProduct_zero]
  exact mul_nonneg (reg_pos _).le (en_nn _)

theorem G_step (v : Coef Z d) (N j : ℕ) : FilterStep (kernel v) (reg j) (G v N j) := by
  refine ⟨reg_pos _,G_short _ _ _,G_symm _ _ _,fun x => ?_⟩
  simpa only [sub_mulVec,mulVec_mulVec] using G_res v N j x

theorem G_origin (v : Coef Z d) (h : j ≤ N) :
    ∃ C, kernel v * C = G v N j ∧ Cost C ((amp j)^2) := by
  rw [G,ite_eq_left h]
  simpa only [reg,inv_inv] using Sharp.inverse (kernel v) (reg_pos j)

theorem G_down_probe (v : Coef Z d) (h : j ≤ N) :
    Probe v (4^d*amp j) (down Z d * G v N j) := by
  obtain ⟨C,hC,hc⟩ := G_origin v h
  refine ⟨projected_short down_short (G_short _ _ _),?_⟩
  refine ⟨up Z d*C,physical hC,?_⟩
  rw [mul_pow]
  exact up_cost.comp hc (by positivity)

theorem G_stem (v : Coef Z d) (h : j ≤ N) :
    stem Z d * G v N j = down Z d * G v N j := by
  rw [stem,Matrix.mul_assoc]
  ext i a
  rw [diagonal_mul]
  by_cases hi : i = empty Z d
  · rw [hi,(G_down_probe v h).empty,mul_zero]
  simp [present,hi]

theorem G_probe (v : Coef Z d) (h : j ≤ N) :
    Probe v (4^d*amp j) (stem Z d * G v N j) := by
  rw [G_stem v h]
  exact G_down_probe v h

end LogRank.Square.Fast.Arc
