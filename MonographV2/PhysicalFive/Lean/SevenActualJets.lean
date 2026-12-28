import SevenResidueCurves
import PhysicalJetCertified
import RayBasis421

/-! A uniform transfer of the ordinary columns, the rank-one fold correction
and the cubic observer on the same actual physical model. -/
namespace StructureCompetition.Physical45.CompensationRoots.SevenPlace
open MF25.RayJet
noncomputable section
set_option maxHeartbeats 1250000
set_option maxRecDepth 8000

abbrev Rows (n : ℕ) := Input Jet → Fin n → Jet

def augK {n : ℕ} (T : Rows n) (a b c : Input K) (i : Fin n) : K :=
  (T (jetZ a c 0) i).d + c.2.2.2.1 * (211 * (T (jetZ a b 0) i).e)

def cubicK {n : ℕ} (T : Rows n) (a b c : Input K) (i : Fin n) : K :=
  (T (jetZ a b c) i).f + (c.2.2.2.1-1)*(T (jetZ a b 0) i).f

def Packed {n : ℕ} (F : Marks45.Chart → Fin n → ℝ) (T : Rows n) :=
  ∀ {Z z}, Jet.ChartTrack Z z → ∀ i, Jet.Tracks (fun t => F (Z t) i) (T z i)

section
variable {n : ℕ} {F : Marks45.Chart → Fin n → ℝ} {T : Rows n}
    {x k y : Marks45.Chart} {a b c : Input K}

theorem jets_core (f : AnalyticAt ℝ F x) (tr : Packed F T)
    (hx : RInput x a) (hk : RInput k b) (hy : RInput y c) (i : Fin n) :
    FRed (fderiv ℝ F x k i) (T (jetZ a b c) i).d ∧
    FRed ((fderiv ℝ (fderiv ℝ F) x k k + fderiv ℝ F x ((2:ℝ) • y)) i)
      (T (jetZ a b c) i).e ∧
    FRed ((fderiv ℝ (fderiv ℝ (fderiv ℝ F)) x k k k +
      (3:ℝ) • fderiv ℝ (fderiv ℝ F) x k ((2:ℝ) • y)) i) (T (jetZ a b c) i).f := by
  have ht := tr (curve_coordinates hx hk hy) i
  have hz := curve_analytic x k y
  have hF : AnalyticAt ℝ F (curve x k y 0) := by rw [curve_zero]; exact f
  have d := (hF.differentiableAt.hasFDerivAt.comp_hasDerivAt 0 hz.differentiableAt.hasDerivAt).deriv
  have d₂ := chain_two hz hF
  have d₃ := chain_three hz hF
  obtain ⟨h₁,h₂,h₃⟩ := eval_jets (hF.comp hz) i
  obtain ⟨r₁,r₂,r₃⟩ := curve_jets x k y
  simp only [curve_zero,r₁,r₂,r₃,map_zero,add_zero] at d d₂ d₃
  have a₁ := ht.red 1 (by decide)
  have a₂ := ht.red 2 (by decide)
  have a₃ := ht.red 3 (by decide)
  rw [d] at h₁
  rw [d₂] at h₂
  rw [d₃] at h₃
  simp only [Function.comp_def] at h₁ h₂ h₃
  rw [h₁] at a₁
  rw [h₂] at a₂
  rw [h₃] at a₃
  exact ⟨a₁,a₂,a₃⟩

theorem aug_red (f : AnalyticAt ℝ F x) (tr : Packed F T)
    (hx : RInput x a) (hk : RInput k b) (hy : RInput y c) (i : Fin n) :
    FRed (aug F x k sigmaCLM y i) (augK T a b c i) := by
  have d := (jets_core f tr hx hy zero_input i).1
  have e := (jets_core f tr hx hk zero_input i).2.1
  simp only [smul_zero,map_zero,add_zero] at e
  have h : FRed ((2:ℝ)⁻¹) 211 := by
    rw [← one_div]
    exact positive_quotient 1 2 211 (by decide) (by decide)
  rw [aug_apply,Pi.add_apply,Pi.smul_apply,quad,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
  exact d.add (hy.sigma.mul (h.mul e))

theorem odd_piece_red (f : AnalyticAt ℝ F x) (tr : Packed F T)
    (hx : RInput x a) (hk : RInput k b) (hy : RInput y c) (i : Fin n) :
    FRed (cubic F x k sigmaCLM y i) (cubicK T a b c i) := by
  have d := (jets_core f tr hx hk hy i).2.2
  have e := (jets_core f tr hx hk zero_input i).2.2
  simp only [smul_zero,map_zero,add_zero] at e
  have hu := d.add ((hy.sigma.sub (FRed.of_nat 1)).mul e)
  convert hu using 1
  rw [cubic_apply,map_smul]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rw [show sigmaCLM y = y.2.2.2.1 from rfl, Nat.cast_one]
  ring
  rw [Nat.cast_one]
  rfl
end

theorem model_tracks : Packed (Marks45.model 0) Jet.modelJ := fun h i => h.model i
theorem shape_tracks : Packed (Marks45.shape 0) Jet.shapeJ := fun h i => h.shape i

#print axioms aug_red
#print axioms odd_piece_red
end
end StructureCompetition.Physical45.CompensationRoots.SevenPlace
