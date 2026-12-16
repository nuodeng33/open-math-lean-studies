import ParityChartC1Rate

/-! # The physical C.1 formula with explicit analytic remainders. -/
noncomputable section
namespace MAIS.CoinLine.ParityChart
open MeasureTheory Set Real Filter Finset
open scoped Topology ENNReal RealInnerProductSpace
open MAIS.CoinLine MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed
attribute [local irreducible] pattern

def chartForceError (η : ℝ) (b : OrthonormalBasis (Fin 3) ℝ E3) (m : Choice)
    (σ : ℝ) (z : Box) :=
  bendVector m σ z.1 (signedRow η b σ z).2

def chartGradient (η : ℝ) (b : OrthonormalBasis (Fin 3) ℝ E3) (m : Choice) : Plane :=
  (η/sideScale η) • planeOf b (baseForce m)

def longError (η : ℝ) (b : OrthonormalBasis (Fin 3) ℝ E3) (m : Choice) (σ : ℝ) (z : Box) :=
  -η*longOf η b (chartForceError η b m σ z)

def planeError (η : ℝ) (b : OrthonormalBasis (Fin 3) ℝ E3) (m : Choice) (σ : ℝ) (z : Box) : Plane :=
  (-(η/sideScale η)) • planeOf b (chartForceError η b m σ z)

def orthoStep (η : ℝ) (b : OrthonormalBasis (Fin 3) ℝ E3) (m : Choice) (σ : ℝ) (z : Box) : Box :=
  let q := rate η b m σ z
  (z.1*q,z.2.1+z.1^2*longError η b m σ z,
   q⁻¹ • (z.2.2+σ • chartGradient η b m+z.1 • planeError η b m σ z))

theorem baseForce_in_plane {η : ℝ} (hη : 0 < η) {b : OrthonormalBasis (Fin 3) ℝ E3}
    (hb : b 0 = unitAxis) (m : Choice) : baseForce m = planeH b (planeOf b (baseForce m)) := by
  have h := reconstruct_hidden hη hb (baseForce m)
  rw [terminal_longOf_eq hη hb,show longitudinal (baseForce m) = 0 from orthogonal_force m 1 0,
    mul_zero] at h
  simpa [terminal,ray] using h

set_option maxRecDepth 4096 in
theorem frozen_ortho_step {η σ : ℝ} {b : OrthonormalBasis (Fin 3) ℝ E3}
    (hη : 0 < η) (hb : b 0 = unitAxis) {z : Box}
    (hs : 0 < z.2.1) (hσ : σ^2=1) (m : Choice) (hq : rate η b m σ z ≠ 0) :
    frozenRow η (pattern m) (signedRow η b σ z) =
      signedRow η b (-σ) (orthoStep η b m σ z) := by
  apply Prod.ext
  · exact frozen_readout hη hs hσ m
  · let h := sideScale η
    let r := z.1
    let s := z.2.1
    let x := z.2.2
    let C := chartForceError η b m σ z
    let q := rate η b m σ z
    let U := (signedRow η b σ z).2
    have hh : h ≠ 0 := (side_pos hη).ne'
    have hU : U = terminal η s+(h*r) • planeH b x := rfl
    have hf : (η*(σ*r)) • force m σ r U =
        (η*(σ*r)) • baseForce m - (η*r^2) • C := by
      rw [force_eq_base_sub,smul_sub,smul_smul]
      change (_ • baseForce m - (η*(σ*r)*(σ*r)) • C) = _
      rw [show η*(σ*r)*(σ*r)=η*r^2 by linear_combination (η*r^2)*hσ]
    have hg : (h*r) • (σ • planeH b (chartGradient η b m)) =
        (η*(σ*r)) • baseForce m := by
      rw [chartGradient,planeH_smul,smul_smul,smul_smul,←baseForce_in_plane hη hb]
      change (h*r*σ*(η/h)) • baseForce m = _
      congr 1
      field_simp [hh]
      <;> ring
    have hx : (h*r) • (r • planeH b (planeError η b m σ z)) =
        (-(η*r^2)) • planeH b (planeOf b C) := by
      rw [planeError,planeH_smul,smul_smul,smul_smul]
      change (h*r*r*(-(η/h))) • planeH b (planeOf b C) = _
      congr 1
      field_simp [hh]
      <;> ring
    have hc : terminal η (r^2*longError η b m σ z) =
        (-(η*r^2)) • terminal η (longOf η b C) := by
      rw [show r^2*longError η b m σ z = (-(η*r^2))*longOf η b C by unfold longError C; ring,
        terminal_smul]
    have hq' : (h*(r*q))*q⁻¹=h*r := by field_simp [q,hq]
    calc
      _ = U+(η*(σ*r)) • force m σ r U := by
        exact congrArg Prod.snd (frozenRow_components η σ r m U)
      _ = terminal η s + (h*r) • planeH b x
          + (η*(σ*r)) • baseForce m - (η*r^2) • C := by rw [hf,hU,add_sub_assoc]
      _ = terminal η (s+r^2*longError η b m σ z)+
          (h*(r*q)) • planeH b
            (q⁻¹ • (x+σ • chartGradient η b m+r • planeError η b m σ z)) := by
        rw [terminal_add,hc,planeH_smul,smul_smul,hq',planeH_add,planeH_add,
          planeH_smul,planeH_smul,smul_add,smul_add,hg,hx]
        rw [show (η*r^2) • C = (η*r^2) • (terminal η (longOf η b C)+planeH b (planeOf b C))
          from congrArg ((η*r^2) • ·) (reconstruct_hidden hη hb C), smul_add,neg_smul,neg_smul]
        abel
      _ = _ := rfl

theorem physical_ortho_step {η σ : ℝ} {b : OrthonormalBasis (Fin 3) ℝ E3}
    (hη : 0 < η) (hb : b 0 = unitAxis) {z : Box} (hs : 0 < z.2.1) (hσ : σ^2=1)
    (m : Choice) (hq : rate η b m σ z ≠ 0)
    (hM : live L (signedRow η b σ z).2 = pattern m) :
    unpack (Z η 1 (rowEq.symm (signedRow η b σ z))) =
      signedRow η b (-σ) (orthoStep η b m σ z) := by
  have hS : unpack (rowEq.symm (signedRow η b σ z)) = signedRow η b σ z := by
    rw [←rowEq_apply,ContinuousLinearEquiv.apply_symm_apply]
  rw [←frozenRow_step (show live L
    (u (rowEq.symm (signedRow η b σ z))) = pattern m from hM),hS]
  exact frozen_ortho_step hη hb hs hσ m hq

#print axioms frozen_ortho_step
#print axioms physical_ortho_step


end MAIS.CoinLine.ParityChart
