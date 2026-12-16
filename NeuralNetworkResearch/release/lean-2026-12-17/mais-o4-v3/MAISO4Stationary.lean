import MAISO4Envelope

/-! # First variation for arbitrary continuous quadratic score paths
The upper envelope is exact at the origin. A least tied network must
therefore make the linear coefficient vanish along every admissible path. -/
open MeasureTheory Set
open scoped BigOperators Classical Topology
namespace MAIS.O4.Rank
noncomputable section

open SparseUniform O4FirstCap
variable {n m : ℕ} {S c : ℝ}



def first (S : ℝ) (W : Net n m) (b : X m) (i : Fin m) (d : X m → ℝ) :=
  ∫ x, residue W b i x * d x ∂inputLaw m S

def quad (S : ℝ) (W : Net n m) (b : X m) (i : Fin m) (d e : X m → ℝ) :=
  ∫ x, C₂ (score W b i x) (x i) (d x) (e x) ∂inputLaw m S

def fourth (S : ℝ) (e : X m → ℝ) := ∫ x, C₄ (e x) ∂inputLaw m S

theorem row_envelope (hS : 0 ≤ S) (hu : S ≤ 1)
    {W U : Net n m} {b a : X m} {i : Fin m} {d e : X m → ℝ}
    (hd : Continuous d) (he : Continuous e) (t : ℝ)
    (hp : ∀ x, score U a i x = score W b i x + t*d x + t^2*e x) :
    row S U a i ≤ row S W b i + (2*t)*first S W b i d + t^2*quad S W b i d e + t^4*fourth S e := by
  have hr := input_integrable hS hu (err_cont ((W.transpose * W) i) (b i) i)
  have hl := (residue_times hS hu W b i hd).const_mul (2*t)
  have hc := score_cont W b i
  have hq : Integrable (fun x => t^2*C₂ (score W b i x) (x i) (d x) (e x)) (inputLaw m S) :=
    input_integrable hS hu (by unfold C₂; fun_prop)
  have hf : Integrable (fun x => t^4*C₄ (e x)) (inputLaw m S) :=
    input_integrable hS hu (by unfold C₄; fun_prop)
  unfold row first quad fourth
  rw [← integral_const_mul,← integral_const_mul,← integral_const_mul,
    ← integral_add hr hl,← integral_add (hr.add'' hl) hq,← integral_add ((hr.add'' hl).add'' hq) hf]
  refine integral_mono_ae (input_integrable hS hu (err_cont _ _ _))
    (((hr.add'' hl).add'' hq).add hf) ?_
  filter_upwards [inputLaw_ae_unit m hS hu] with x hx
  change (x i - relu (score U a i x))^2 ≤ _
  rw [hp]
  exact majorant (hx.1 i) _ _ _ _

theorem stationary (hS : 0 ≤ S) (hu : S ≤ 1)
    {W : Net n m} {b : X m} (h : optimum S 1 W b)
    {d e : Fin m → X m → ℝ} (hd : ∀ i, Continuous (d i)) (he : ∀ i, Continuous (e i))
    (hp : ∀ t : ℝ, ∃ U : Net n m, ∃ a : X m,
      ∀ i x, score U a i x = score W b i x + t*d i x + t^2*e i x) :
    ∑ i, first S W b i (d i) = 0 := by
  apply lin_zero (D := ∑ i, quad S W b i (d i) (e i)) (E := ∑ i, fourth S (e i))
  intro t
  obtain ⟨U,a,ha⟩ := hp t
  have hle := h.2.trans_le (cap_lower (unrestricted U) a)
  rw [tied_total, tied_total] at hle
  have h1 := hle.trans (Finset.sum_le_sum fun i _ => row_envelope hS hu (hd i) (he i) t (ha i))
  simp only [Finset.sum_add_distrib, ←Finset.mul_sum] at h1
  linarith

theorem bias_stationary (hS : 0 ≤ S) (hu : S ≤ 1)
    {W : Net n m} {b : X m} (h : optimum S 1 W b) (j : Fin m) :
    (∫ x, residue W b j x ∂inputLaw m S) = 0 := by
  have hs : ∑ i, first S W b i (fun _ => if i=j then 1 else 0) = 0 := by
    refine stationary (e := fun _ _ => 0) hS hu h (fun _ => continuous_const)
      (fun _ => continuous_const) fun t => ?_
    refine ⟨W,fun i => b i + t*(if i=j then 1 else 0), fun i x => ?_⟩
    unfold score affineRow
    ring
  rw [Finset.sum_eq_single j] at hs
  · simpa [first] using hs
  · intro i _ hij
    simp [first,hij]
  · simp

#print axioms stationary
#print axioms bias_stationary

end
end MAIS.O4.Rank
