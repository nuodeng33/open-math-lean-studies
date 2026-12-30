module

public import LogRank.ArcBandSlices

/-! Change on separated inputs for the full filtered product and for each output band. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Arc

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression Sobolev
variable {Z : Type} [Fintype Z] {d N j m : ℕ} {v : Coef Z d} {P : Op Z d} {t : ℝ}

theorem G_link (v : Coef Z d) (N j : ℕ) :
    G v N j * link Z d = Sobolev.blend (down Z d * G v N j) := by
  simp only [link,Sobolev.blend,shared,transpose_mul,G_symm,Matrix.mul_assoc]

theorem G_swap (hv : central v) (hj : j ≤ N) (x y : Coef Z d) :
    (G v N j * link Z d) *ᵥ Moment.tens x y =
      (G v N j * link Z d) *ᵥ Moment.tens y x := by
  rw [G_link,blend_pair,blend_pair,(G_down_probe v hj).exchange hv]

theorem G_left (v : Coef Z d) (hj : j ≤ N) (hf : FilterStep (kernel v) t P)
    (x y : Coef Z d) :
    en ((G v N j * link Z d) *ᵥ Moment.tens x y -
      (G v N j * link Z d) *ᵥ Moment.tens (P *ᵥ x) y) ≤
      8 * (t*(amp j)^2) * (en x * en y) := by
  obtain ⟨C,hC,hc⟩ := G_origin v hj
  have ht := hf.pos
  apply en_dual _ (mul_nonneg (by positivity) (mul_nonneg (en_nn _) (en_nn _)))
  intro z
  rw [dotProduct_sub,G_link,apply_kernel hC,apply_kernel hC,
    dotProduct_comm (P *ᵥ x) _,adjoint P,hf.symm,dotProduct_comm _ x,← dotProduct_sub]
  have hb := hf.res (attached y (C *ᵥ z))
  apply (Angle.cs _ _).trans
  change en x * _ ≤ _
  have hl := (attached_bound y (C *ᵥ z)).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hc z) (en_nn y)) (by norm_num))
  exact (mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_left hl ht.le))
    (en_nn x)).trans_eq (by ring)

theorem G_pair (hv : central v) (hj : j ≤ N) (hf : FilterStep (kernel v) t P) :
    PairCost (G v N j * link Z d - G v N j * link Z d * kronecker P P)
      (32*t*(amp j)^2) := by
  intro x y
  rw [sub_mulVec,← mulVec_mulVec _ _ (kronecker P P),kron_tens,en_pair]
  apply (en_tri _ ((G v N j * link Z d) *ᵥ Moment.tens (P *ᵥ x) y) _).trans
  have he : en ((G v N j * link Z d) *ᵥ Moment.tens (P *ᵥ x) y -
      (G v N j * link Z d) *ᵥ Moment.tens (P *ᵥ x) (P *ᵥ y)) ≤
        8*(t*(amp j)^2)*(en y * en x) := by
    rw [G_swap hv hj (P *ᵥ x) y,G_swap hv hj (P *ᵥ x) (P *ᵥ y)]
    have hp := hf.pos
    exact (G_left v hj hf _ _).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hf.short x) (en_nn _)) (by positivity))
  apply (mul_le_mul_of_nonneg_left (add_le_add (G_left v hj hf x y) he)
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq
  ring

theorem G_change (hv : central v) (hj : j ≤ N) (m : ℕ) :
    PairCost (G v N j * link Z d - G v N j * link Z d * kronecker (G v N m) (G v N m))
      (32*reg m*(amp j)^2) :=
  G_pair hv hj (G_step v N m)

theorem J_change (hv : central v) (hj : j ≤ N) (m : ℕ) :
    PairCost (J v N j * link Z d - J v N j * link Z d * kronecker (G v N m) (G v N m))
      (32*reg m*(amp j)^2) := by
  intro x y
  have h := (J_short v N j _).trans (G_change hv hj m x y)
  rwa [Moment.test,mulVec_mulVec,Matrix.mul_sub,← Matrix.mul_assoc,← Matrix.mul_assoc,
    ← Matrix.mul_assoc,J_G v N le_rfl] at h

end LogRank.Square.Fast.Arc
