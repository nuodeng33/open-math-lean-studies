module

public import RankCompetition.NR01.TransferAngle
public import RankCompetition.NR01.FluxDeriv
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-! Chain rules for the polynomial flux applied to the two logarithmic
derivatives. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Real Finset
open scoped ContDiff

namespace RankCompetition.NR01.Transfer

open RankCompetition.NR01.Flux

variable {z : Pt} {f g : Field} {a b c d₁ : ℝ}

lemma Jet.binary (hf : Jet f z a b) (hg : Jet g z c d₁)
    (φ : ℝ → ℝ → ℝ) {A B : ℝ}
    (h : DifferentiableAt ℝ (fun p : Pt => φ p.1 p.2) (f z, g z))
    (hA : HasDerivAt (fun t => φ t (g z)) A (f z))
    (hB : HasDerivAt (fun t => φ (f z) t) B (g z)) :
    Jet (fun p => φ (f p) (g p)) z (A*a+B*c) (A*b+B*d₁) := by
  let Φ := fun p : Pt => φ p.1 p.2
  let L := fderiv ℝ Φ (f z, g z)
  have hl : L (1,0) = A :=
    (h.hasFDerivAt.comp_hasDerivAt (l := Φ) (l' := L) (f z)
      ((hasDerivAt_id' (f z)).prodMk (hasDerivAt_const (f z) (g z)))).unique hA
  have hr : L (0,1) = B :=
    (h.hasFDerivAt.comp_hasDerivAt (l := Φ) (l' := L) (g z)
      ((hasDerivAt_const (g z) (f z)).prodMk (hasDerivAt_id' (g z)))).unique hB
  have he (x y : ℝ) : L (x,y) = A*x+B*y := by
    rw [show ((x,y):Pt) = x • ((1,0):Pt) + y • ((0,1):Pt) by simp [Prod.smul_mk,Prod.mk_add_mk]]
    rw [map_add,map_smul,map_smul,hl,hr]
    simp [mul_comm]
  have hj := h.hasFDerivAt.comp (g := Φ) (g' := L) z (hf.reg.hasFDerivAt.prodMk hg.reg.hasFDerivAt)
  change Jet (Φ ∘ fun p => (f p, g p)) z _ _
  refine ⟨hj.differentiableAt, ?_, ?_⟩
  · rw [← hf.dx, ← hg.dx]
    unfold Dx
    rw [hj.fderiv]
    change z.2 * L (fderiv ℝ f z (1,0), fderiv ℝ g z (1,0)) = _
    rw [he]
    ring
  · rw [← hf.dt, ← hg.dt]
    unfold Dt
    rw [hj.fderiv]
    change z.2 * L (fderiv ℝ f z (0,1), fderiv ℝ g z (0,1)) = _
    rw [he]
    ring

namespace Wave

def applyPoly (w : Wave) (φ : ℝ → ℝ → ℝ) (z : Pt) := φ (w.u z) (w.v z)

variable {w : Wave}

lemma Solves.applyPoly_reg (h : w.Solves z) {φ : ℝ → ℝ → ℝ}
    (he : ContDiff ℝ 1 (fun v : Pt => φ v.1 v.2)) :
    Once (w.applyPoly φ) z :=
  he.contDiffAt.comp z (ContDiffAt.prodMk h.smooth_u.once h.smooth_v.once)

lemma regular_f1 : ContDiff ℝ 1 (fun v : Pt => f1 v.1 v.2) := by
  unfold f1
  fun_prop

lemma Solves.jet_f1 (h : w.Solves z) :
    Jet (w.applyPoly f1) z
      (w.applyPoly f1u z * w.α z + w.applyPoly f1v z * (w.β z - w.u z))
      (w.applyPoly f1u z * w.β z + w.applyPoly f1v z * (-d (w.u z) (w.v z) - w.α z)) :=
  h.angle.binary h.tilt f1 (regular_f1.differentiable one_ne_zero _)
    (f1_du _ _) (f1_dv _ _)

lemma regular_f2 : ContDiff ℝ 1 (fun v : Pt => f2 v.1 v.2) := by
  unfold f2
  fun_prop

lemma Solves.jet_f2 (h : w.Solves z) :
    Jet (w.applyPoly f2) z
      (w.applyPoly f2u z * w.α z + w.applyPoly f2v z * (w.β z - w.u z))
      (w.applyPoly f2u z * w.β z + w.applyPoly f2v z * (-d (w.u z) (w.v z) - w.α z)) :=
  h.angle.binary h.tilt f2 (regular_f2.differentiable one_ne_zero _)
    (f2_du _ _) (f2_dv _ _)

lemma regular_g1 : ContDiff ℝ 1 (fun v : Pt => g1 v.1 v.2) := by
  unfold g1
  fun_prop

lemma Solves.jet_g1 (h : w.Solves z) :
    Jet (w.applyPoly g1) z
      (w.applyPoly g1u z * w.α z + w.applyPoly g1v z * (w.β z - w.u z))
      (w.applyPoly g1u z * w.β z + w.applyPoly g1v z * (-d (w.u z) (w.v z) - w.α z)) :=
  h.angle.binary h.tilt g1 (regular_g1.differentiable one_ne_zero _)
    (g1_du _ _) (g1_dv _ _)

lemma regular_g2 : ContDiff ℝ 1 (fun v : Pt => g2 v.1 v.2) := by
  unfold g2
  fun_prop

lemma Solves.jet_g2 (h : w.Solves z) :
    Jet (w.applyPoly g2) z
      (w.applyPoly g2u z * w.α z + w.applyPoly g2v z * (w.β z - w.u z))
      (w.applyPoly g2u z * w.β z + w.applyPoly g2v z * (-d (w.u z) (w.v z) - w.α z)) :=
  h.angle.binary h.tilt g2 (regular_g2.differentiable one_ne_zero _)
    (g2_du _ _) (g2_dv _ _)

end Wave

end RankCompetition.NR01.Transfer
