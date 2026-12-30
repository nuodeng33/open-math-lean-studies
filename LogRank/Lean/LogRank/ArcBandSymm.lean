module

public import LogRank.ArcBandProduct

/-! The compressed product is symmetric in both inputs for central moments. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Arc

open Finset Matrix Jet Compression
open scoped Classical
variable {Z : Type} [Fintype Z] {d j N : ℕ} {v : Coef Z d}

theorem J_probe (v : Coef Z d) (hj : j ≤ N) :
    Probe v (4^d*amp j) (stem Z d * J v N j) := by
  have h := G_probe v hj
  obtain ⟨C,hC,hc⟩ := h.factor
  rw [← G_J v N (le_refl j),← Matrix.mul_assoc]
  refine ⟨projected_short h.short (J_short _ _ _),C * J v N j,?_,?_⟩
  · rw [← Matrix.mul_assoc,hC]
  simpa only [mul_one] using hc.comp (cost_one (J_short v N j)) (sq_nonneg _)

theorem J_swap (hv : central v) (hj : j ≤ N) (x y : Coef Z d) :
    (J v N j * link Z d) *ᵥ Moment.tens x y =
      (J v N j * link Z d) *ᵥ Moment.tens y x := by
  have h := congrArg (fun z => J v N j *ᵥ z) (G_swap hv hj x y)
  simpa only [mulVec_mulVec,← Matrix.mul_assoc,J_G v N (le_refl j)] using h

theorem bandMix_swap (hv : central v) (hj : j ≤ N) (x y : Coef Z d) :
    bandMix v N j *ᵥ Moment.tens x y = bandMix v N j *ᵥ Moment.tens y x := by
  rw [bandMix,← mulVec_mulVec,← mulVec_mulVec _ _ (kronecker _ _),kron_tens,kron_tens,
    G_swap hv hj]

omit [Fintype Z] in
private theorem pure_single (a b : Key Z d) :
    Moment.tens (Pi.single a (1:ℝ)) (Pi.single b (1:ℝ)) = Pi.single (a,b) (1:ℝ) := by
  funext ⟨x,y⟩
  simp [Moment.tens,Pi.single_apply,mul_ite,ite_and]
  split_ifs <;> rfl

theorem bandMix_symm (hv : central v) (hj : j ≤ N) (i a b : Key Z d) :
    bandMix v N j i (a,b) = bandMix v N j i (b,a) := by
  have h := bandMix_swap hv hj (Pi.single a 1) (Pi.single b 1)
  rw [pure_single,pure_single,mulVec_single_one,mulVec_single_one] at h
  exact congrFun h i

end LogRank.Square.Fast.Arc
