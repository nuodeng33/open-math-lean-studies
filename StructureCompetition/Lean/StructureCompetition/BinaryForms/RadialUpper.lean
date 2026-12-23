module

public import StructureCompetition.BinaryForms.Annihilation

/-! Exponential upper bound on the paired differences of the radial norm power at the separated test point. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d : ℕ} {S : Finset ℝ} {P : ℝ[X]} {b t : ℝ}

def planePower (d : ℕ) (z : ℂ) := ‖z‖^d

theorem LightEnergy.power_bound (h : LightEnergy d P) (hd : 0<d) (hb : Balanced d P) :
    BinaryForms.energy d P*(93/100:ℝ)^d≤exp (-65*d/1000) := by
  have he := h.decay hd hb (m := 0) (by omega)
  rw [Nat.sub_zero] at he
  have hh := mul_le_mul_of_nonneg_right (show (1:ℝ)≤d by exact_mod_cast hd)
    (BinaryForms.energy_nonneg d P)
  rw [one_mul] at hh
  exact (mul_le_mul_of_nonneg_right hh (by positivity)).trans
    (he.trans (Real.exp_le_exp.mpr (by linarith only [Nat.cast_nonneg d (α := ℝ)])))

theorem CriticalFrame.radial_upper (h : CriticalFrame d P b S) (hb : Balanced d P)
    (ht : 2/π≤|traceForm d (rotor d P) t|) (hl : LightEnergy d P)
    (hc : d<2*(contacts d P).ncard) :
    let J := outsideAngles S t (π/8)
    |paired (shiftList (meshWidth d) J.toList) (planePower d) (cis (t+π/4))|≤
      3*exp (-65*d/1000) := by
  let J := outsideAngles S t (π/8)
  let V := shiftList (meshWidth d) J.toList
  let z := cis (t+π/4)
  have hm : 280*J.card<d := h.concentrated hb ht hl
  have hd : 0<d := by omega
  obtain ⟨σ,hσ,he⟩ := h.window_plane hb ht hl hc
  have hv : |paired V (fun z => planeForm d P z-σ*planePower d z) z|≤2*exp (-65*d/1000) := by
    apply paired_le _ _ _ (shift_norm (mesh_pos hd) _)
    intro x hx
    rw [shift_length,Finset.length_toList] at hx
    exact he _ (hx.trans (displacement hm))
  rw [paired_sub,paired_scale] at hv
  have hh : |paired V (planeForm d P) z|≤exp (-65*d/1000) :=
    (h.test_output hb rfl hm).trans (hl.power_bound hd hb)
  have hg := abs_sub_abs_le_abs_sub (σ*paired V (planePower d) z) (paired V (planeForm d P) z)
  rw [abs_mul,hσ,one_mul,abs_sub_comm] at hg
  change |paired V (planePower d) z|≤_
  linarith only [hv,hh,hg]

end
end StructureCompetition.BinaryForms
