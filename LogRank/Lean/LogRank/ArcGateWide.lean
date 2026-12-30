module

public import LogRank.ArcGateJoin
public import LogRank.ArcGateSupport

/-! At the full projection the enlarged input computes exactly the original joined coefficient. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Arc

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression
variable {Z : Type} [Fintype Z] {d : ℕ}
    {f g : Coef Z d} {G H J P : Op Z d} {B : Bi Z d}

open GateProof in
theorem left_wide {k : ℕ} {t : ℝ} (hg : Gᵀ = G) (hgg : G*G = G)
    (hb : ∀ i a b, B i (a,b) = B i (b,a)) (ht : 0 < t)
    (hf : DegreeLE f k) (hd : k+k = d) (r : ℝ) (s h : ℕ) :
    wideJoined r G B 1 t f s h = joined r 1 (bent B * G) (shared (bent B * G)) f s h := by
  funext y g
  have hi : (1 : Op Z d)ᵀ = 1 := transpose_one
  rw [wideJoined,projected hg hgg hi (Matrix.one_mul G) (Matrix.mul_one G)
    (Matrix.one_mul (1 : Op Z d)) ht,joint_id]
  have he : kronecker (1 : Matrix (Branch Z d) (Branch Z d) ℝ)
      (1 : Matrix (Branch Z d) (Branch Z d) ℝ) = 1 := by
    ext ⟨i,j⟩ ⟨a,b⟩
    simp [Matrix.kronecker,Matrix.one_apply,ite_and,mul_ite]
    split_ifs <;> rfl
  have hs := strokes_move r (1 : Op Z d) (bundle Z d) (bent B * G) f s h g
  rw [Matrix.one_mul] at hs
  rw [he,Matrix.mul_one,hs,wideStack_pair,wideStack_sq]
  have hc := joined_agree (M := shared (bent B * G))
    (N := gate B G * kronecker (bundle Z d)ᵀ (bundle Z d)ᵀ)
    (fun i a b ha hb' => gate_on hg hb ((Nat.add_le_add ha hb').trans hd.le) i)
    hf r (bent B * G) s h
  exact congrFun (congrFun hc.symm y) g

end LogRank.Square.Fast.Arc
