import Chapter10SelectCluster
import Mathlib.Topology.Compactness.Compact

/-! Projective exclusion for arbitrary small perturbations of all the coefficients
of the position polynomial, the cleared upper equation and the two pivots. -/

namespace StructureCompetition.Physical45.CompensationRoots.Selection
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 600000

open Set Filter Topology BoxCheck.Four

abbrev Direction := ℝ × ℝ
abbrev Coeff := Fin 6 → ℝ
abbrev Changes := Coeff × (Fin 8 → ℝ) × Triple × Triple

def form (c : Coeff) (x : Direction) : ℝ :=
  c 0*x.2^5 + c 1*x.1*x.2^4 + c 2*x.1^2*x.2^3 +
  c 3*x.1^3*x.2^2 + c 4*x.1^4*x.2 + c 5*x.1^5

def base (y : ℝ) : Coeff := ![pos0 y, pos1 y, pos2 y, pos3 y, 0, 0]

def ratio (x : Direction) := x.2/x.1

theorem form_scale (c : Coeff) (x : Direction) (t : ℝ) : form c (t • x) = t^5 * form c x := by
  simp only [form, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem form_finite (y : ℝ) {x : Direction} (hn : x.2 ≠ 0) :
    form (base y) x = x.2^5*finiteTest y (x.1/x.2) := by
  simp [form, base, finiteTest]
  field_simp

theorem form_reversed (y v : ℝ) :
    form (base y) (1,v) = v^2*residual y v := by
  simp [form, base, residual]
  ring

theorem form_roots (z : Roots) (r : AtRoot z) {x : Direction}
    (hn : x ≠ 0) (h : form (base z.x0) x = 0) :
    x.1 ≠ 0 ∧ (ratio x = 0 ∨ ∃ i, ratio x = finitePos z i) := by
  by_cases hs : x.2 = 0
  · have hr : x.1 ≠ 0 := fun hr => hn (Prod.ext hr hs)
    exact ⟨hr, Or.inl (by simp [ratio,hs])⟩
  rw [form_finite z.x0 hs] at h
  have hf := (mul_eq_zero.mp h).resolve_left (pow_ne_zero 5 hs)
  have hr : x.1 ≠ 0 := by
    intro e
    rw [e,zero_div] at hf
    exact (finite_signs r.hy).2.2.1.ne hf
  exact ⟨hr, Or.inr ((roots_complete z r _).mp (by simpa only [ratio,inv_div] using hf))⟩

def addPoly {n : ℕ} (c : Fin n → ℝ) (v : ℝ) : ℝ := ∑ i, c i * v^i.val

def pivot (y : ℝ) (c : Changes) (v : ℝ) :=
  upperDen v (y-tangentSlope y*v) + addPoly c.2.2.1 v

def discr (y : ℝ) (c : Changes) (v : ℝ) :=
  1-4*v*((-1-y)+tangentSlope y*v) + addPoly c.2.2.2 v

def cleared (y : ℝ) (p : Datum) (c : Changes) (v : ℝ) : ℝ :=
  let Y := y-tangentSlope y*v
  upperNumerator p.a p.l p.e v Y - upperWhole v Y * (p.h+v*p.s) + addPoly c.2.1 v

private theorem cleared_holds {y : ℝ} (hy : y ∈ Ioo lo hi)
    (p : Datum) (v b : ℝ) (hv : Allowed y v)
    (hm : p.curve y v = p.h + v*p.s + b) :
    cleared y p 0 v = upperWhole v (y-tangentSlope y*v) * b := by
  have hD : 1-4*v*(-1-(y-tangentSlope y*v)) ≠ 0 := by
    rw [show -1-(y-tangentSlope y*v) = (-1-y)+tangentSlope y*v by ring]
    exact (discriminant_all hy _).ne'
  have hc := upper_cleared p.a p.l p.e _ _ (upperDen_guard hy hv) hD
  change upperWhole _ _ * p.curve y v = _ at hc
  rw [hm] at hc
  simp only [cleared, Prod.fst_zero, Prod.snd_zero, addPoly, Pi.zero_apply, zero_mul,
    Finset.sum_const_zero, add_zero]
  rw [← hc]
  ring

theorem cleared_finite {y : ℝ} {w : Triple} (hy : y ∈ Ioo lo hi)
    (hp : Phi y = 0) (hw : Positions y w) (d : Triple) (i : Fin 3) :
    cleared y (assign y w d) 0 (w i) =
      upperWhole (w i) (y-tangentSlope y*w i) * d i := by
  have hv : Allowed y (w i) := Or.inr (hw.root i)
  have hm := (assign_fits hy hp w d).value _ hv
  rw [signal_value hw d i] at hm
  exact cleared_holds hy _ _ _ hv hm

#print axioms cleared_finite
end
end StructureCompetition.Physical45.CompensationRoots.Selection
