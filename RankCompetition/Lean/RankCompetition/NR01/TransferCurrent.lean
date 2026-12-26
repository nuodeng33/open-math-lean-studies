module

public import RankCompetition.NR01.TransferChain
public import RankCompetition.NR01.TransferBranch

/-! A flux with nonnegative divergence for one source, after subtracting
its squared tangential derivative. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Real Finset

namespace RankCompetition.NR01.Transfer

open RankCompetition.NR01.Flux

/-- Interface with the polynomial certificate. -/
def Certificate : Prop :=
  ∀ u v r₁ r₂ α β : ℝ, u^2 + v^2 + v ≤ 2 →
    (α-a0 u v)^2 + (β-b0 u v)^2 ≤ (radius u v)^2 →
    (u-r₁)^2 + (v-r₂)^2 ≤ 1 →
    0 ≤ 18 * (r₁^2+r₂^2+1-((u-r₁)^2+(v-r₂)^2)) - u^2 +
      ef u v r₁ r₂ α β + jg u v r₁ r₂ α β

namespace Wave

def lx (w : Wave) (z : Pt) :=
  18*w.u z + w.applyPoly f1 z +
    (w.applyPoly g1 z * Dt w.u z + w.applyPoly g2 z * Dt w.v z)

def lt (w : Wave) (z : Pt) :=
  18*w.v z + w.applyPoly f2 z -
    (w.applyPoly g1 z * Dx w.u z + w.applyPoly g2 z * Dx w.v z)

def quotient (w : Wave) (m : Field) (z : Pt) := w.F z / m z
def density (w : Wave) (m : Field) (z : Pt) := w.quotient m z ^ 2

def currentX (w : Wave) (m : Field) (z : Pt) := w.density m z * w.lx z
def currentT (w : Wave) (m : Field) (z : Pt) := w.density m z * w.lt z

variable {w : Wave} {z : Pt} {m : Field}

lemma Solves.lx_reg (h : w.Solves z) : Once w.lx z := by
  exact ((contDiffAt_const.mul h.smooth_u.once).add (h.applyPoly_reg regular_f1)).add
    ((ContDiffAt.mul (h.applyPoly_reg regular_g1) h.smooth_u.dt.once).add
      (ContDiffAt.mul (h.applyPoly_reg regular_g2) h.smooth_v.dt.once))

lemma Solves.lt_reg (h : w.Solves z) : Once w.lt z := by
  exact ((contDiffAt_const.mul h.smooth_v.once).add (h.applyPoly_reg regular_f2)).sub
    ((ContDiffAt.mul (h.applyPoly_reg regular_g1) h.smooth_u.dx.once).add
      (ContDiffAt.mul (h.applyPoly_reg regular_g2) h.smooth_v.dx.once))

lemma current_reg (h : w.Solves z) (hm : Gauge m z) :
    Once (w.currentX m) z ∧ Once (w.currentT m) z := by
  have he : Once (w.density m) z := (ContDiffAt.div h.sf.once hm.reg hm.pos.ne').pow 2
  exact ⟨ContDiffAt.mul he h.lx_reg, ContDiffAt.mul he h.lt_reg⟩

lemma density_jet (h : w.Solves z) (hm : Gauge m z) :
    Jet (w.density m) z (2*w.density m z*(w.u z - qx m z))
      (2*w.density m z*(w.v z - qt m z)) := by
  have hf := h.pos
  have ha := hm.pos
  apply (h.jf.div hm.jet ha.ne').sq.adjust <;>
    simp only [density,quotient,u,v] <;> field_simp
  ring

set_option maxHeartbeats 800000 in
lemma coefficient_identity (h : w.Solves z) (r s : ℝ) :
    Dx w.lx z + Dt w.lt z + 2*r*w.lx z + 2*s*w.lt z =
      18 * (r^2+s^2+1-((w.u z-r)^2+(w.v z-s)^2)) +
      ef (w.u z) (w.v z) r s (w.α z) (w.β z) +
      jg (w.u z) (w.v z) r s (w.α z) (w.β z) := by
  have hjx := ((h.angle.scale 18).add h.jet_f1).add
    ((h.jet_g1.mul (selfJet h.smooth_u.dt.diff)).add
      (h.jet_g2.mul (selfJet h.smooth_v.dt.diff)))
  have hjt := ((h.tilt.scale 18).add h.jet_f2).sub
    ((h.jet_g1.mul (selfJet h.smooth_u.dx.diff)).add
      (h.jet_g2.mul (selfJet h.smooth_v.dx.diff)))
  have eu := sub_eq_iff_eq_add.mp (smooth_comm h.smooth_u)
  have ev := sub_eq_iff_eq_add.mp (smooth_comm h.smooth_v)
  unfold lx lt
  rw [hjx.dx, hjt.dt, eu, ev, h.angle.dx, h.angle.dt, h.tilt.dx, h.tilt.dt]
  unfold applyPoly ef jg d
  ring

lemma div_current (cert : Certificate) (h : w.Solves z) (hm : Gauge m z) :
    w.density m z * (w.u z)^2 ≤ Dx (w.currentX m) z + Dt (w.currentT m) z := by
  let r := w.u z - qx m z
  let s := w.v z - qt m z
  have he : (w.u z - r)^2 + (w.v z - s)^2 ≤ 1 := by
    simpa only [r,s,sub_sub_cancel] using hm.disk
  have e := cert _ _ r s _ _ h.disks.1 h.disks.2 he
  have ec : (w.u z)^2 ≤ Dx w.lx z + Dt w.lt z + 2*r*w.lx z + 2*s*w.lt z := by
    rw [coefficient_identity h]
    linarith only [e]
  have hp := mul_le_mul_of_nonneg_left ec (show 0 ≤ w.density m z from sq_nonneg _)
  unfold currentX currentT
  rw [((density_jet h hm).mul (selfJet h.lx_reg.diff)).dx,
    ((density_jet h hm).mul (selfJet h.lt_reg.diff)).dt]
  exact hp.trans_eq (by unfold r s; ring)

end Wave

end RankCompetition.NR01.Transfer
