module

public import RankCompetition.NR01.TransferWave

/-! The vector of weighted logarithmic derivatives of `F/t` and its
first derivatives, including the two disk constraints. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Real Finset
open scoped ContDiff

namespace RankCompetition.NR01.Transfer.Wave

open RankCompetition.NR01.Flux

def u (w : Wave) (z : Pt) := w.U z / w.F z
def v (w : Wave) (z : Pt) := w.V z / w.F z
def α (w : Wave) (z : Pt) := w.X z / w.F z - (w.u z)^2
def β (w : Wave) (z : Pt) := w.Y z / w.F z - w.u z * w.v z

variable {w : Wave} {z : Pt}

lemma Solves.smooth_u (h : w.Solves z) : Smooth w.u z :=
  ContDiffAt.div h.su h.sf h.pos.ne'

lemma Solves.smooth_v (h : w.Solves z) : Smooth w.v z :=
  ContDiffAt.div h.sv h.sf h.pos.ne'

lemma Solves.angle (h : w.Solves z) : Jet w.u z (w.α z) (w.β z) := by
  have hf := h.pos
  apply (h.ju.div h.jf hf.ne').adjust <;> simp only [α, β, u, v] <;> field_simp
  ring

lemma Solves.tilt (h : w.Solves z) :
    Jet w.v z (w.β z - w.u z) (-d (w.u z) (w.v z) - w.α z) := by
  have hf := h.pos
  apply (h.jv.div h.jf hf.ne').adjust <;> simp only [α, β, u, v, d] <;> field_simp <;> ring

lemma Solves.disks (h : w.Solves z) :
    (w.u z)^2 + (w.v z)^2 + w.v z ≤ 2 ∧
    (w.α z - a0 (w.u z) (w.v z))^2 + (w.β z - b0 (w.u z) (w.v z))^2 ≤
      radius (w.u z) (w.v z) ^ 2 := by
  have H := h.moments.scale (inv_nonneg.mpr h.pos.le)
  rw [inv_mul_cancel₀ h.pos.ne', inv_mul_eq_div, inv_mul_eq_div, inv_mul_eq_div,
    inv_mul_eq_div] at H
  apply moment_disks
  simpa only [α, β, u, v, sub_add_cancel] using H

def low (w : Wave) (z : Pt) := w.F z / z.2

lemma Solves.low_jet (h : w.Solves z) (ht : 0 < z.2) :
    Jet w.low z (w.low z * w.u z) (w.low z * w.v z) := by
  have hf := h.pos
  apply (h.jf.div (Jet.second z) ht.ne').adjust <;>
    simp only [low, u, v] <;> field_simp <;> ring

end RankCompetition.NR01.Transfer.Wave
