module

public import RankCompetition.NR01.TransferAngle

/-! The mixed stress tensor. Its divergence equals the product of two
tangential derivatives, up to a factor of two. This local identity avoids
an improper integral of a differentiated convolution. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Real Finset

namespace RankCompetition.NR01.Transfer

open RankCompetition.NR01.Flux

namespace Wave

def cross (w b : Wave) (z : Pt) := w.low z * b.low z

def stressX (w b : Wave) (z : Pt) :=
  cross w b z * ((-1) * (w.u z * b.v z + b.u z * w.v z))

def stressT (w b : Wave) (z : Pt) :=
  cross w b z * (1 + w.u z * b.u z - w.v z * b.v z)

variable {w b : Wave} {z : Pt}

lemma Solves.low_reg (h : w.Solves z) (ht : 0 < z.2) : Once w.low z :=
  ContDiffAt.div h.sf.once contDiffAt_snd ht.ne'

lemma stress_reg (h : w.Solves z) (k : b.Solves z) (ht : 0 < z.2) :
    Once (stressX w b) z ∧ Once (stressT w b) z := by
  have he := ContDiffAt.mul (h.low_reg ht) (k.low_reg ht)
  have hu := h.smooth_u.once
  have hv := h.smooth_v.once
  have hu' := k.smooth_u.once
  have hv' := k.smooth_v.once
  exact ⟨he.mul (contDiffAt_const.mul ((ContDiffAt.mul hu hv').add (ContDiffAt.mul hu' hv))),
    he.mul ((contDiffAt_const.add (ContDiffAt.mul hu hu')).sub (ContDiffAt.mul hv hv'))⟩

lemma div_stress (h : w.Solves z) (k : b.Solves z) (ht : 0 < z.2) :
    Dx (stressX w b) z + Dt (stressT w b) z =
      2 * cross w b z * w.u z * b.u z := by
  have he := (h.low_jet ht).mul (k.low_jet ht)
  have hx := he.mul (((h.angle.mul k.tilt).add (k.angle.mul h.tilt)).scale (-1))
  have hv := he.mul (((Jet.const z 1).add (h.angle.mul k.angle)).sub (h.tilt.mul k.tilt))
  unfold stressX stressT cross
  rw [hx.dx, hv.dt]
  unfold d
  ring

end Wave

end RankCompetition.NR01.Transfer
