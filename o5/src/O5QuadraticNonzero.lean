module

public import O5QuadraticReach

@[expose] public section

/-! A nonzero stationary endpoint of the actual squared-activation
objective cannot have a zero centered logit tensor. -/
open MAIS.Decay MAIS.SelectionRadial MAIS.SelectionEnergy MAIS.SelectionNonzeroLimit Filter
open scoped Topology
namespace MAIS.O5Regular
noncomputable section
variable {G I : Type} [Group G] [Fintype G] [DecidableEq G] [Fintype I]

def QuadraticCritical (rate : ℝ) (p : Params I G) : Prop :=
  ∀ d, HasDerivAt (fun s : ℝ => quadraticObjective rate (p+s • d)) 0 0

omit [Group G] [Fintype G] [DecidableEq G] in
theorem quadraticDLogits_radial (p : Params I G) (a b c : G) :
    quadraticDLogits p p a b c = 3 * quadraticLogits p a b c := by
  simp only [quadraticDLogits,quadraticLogits,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem quadraticDataPartial_eq_zero (p : Params I G) (h : quadraticCentered p = 0) :
    quadraticDataPartial p p = 0 := by
  have hL (a b c : G) : quadraticLogits p a b c = mean (quadraticLogits p a b) := by
    exact sub_eq_zero.mp (congrFun (congrFun (congrFun h a) b) c)
  have hrow (a b : G) :
      (∑ c, softmaxQ (quadraticLogits p a b) c * quadraticDLogits p p a b c) -
        quadraticDLogits p p a b (a*b) = 0 := by
    simp only [quadraticDLogits_radial]
    have hS : (∑ c, softmaxQ (quadraticLogits p a b) c * (3 * quadraticLogits p a b c)) =
        ∑ c, softmaxQ (quadraticLogits p a b) c * (3 * mean (quadraticLogits p a b)) :=
      Finset.sum_congr rfl fun c _ => congrArg
        (fun x => softmaxQ (quadraticLogits p a b) c * (3*x)) (hL a b c)
    rw [hS,← Finset.sum_mul,softmaxQ_sum,one_mul,hL,sub_self]
  simp only [quadraticDataPartial,tableMean,hrow,Finset.sum_const_zero,zero_div]

theorem nonzero_quadratic_critical_logits {rate : ℝ} (hrate : 0 < rate)
    {p₀ : Params I G} (hp₀ : p₀ ≠ 0) (hcrit : QuadraticCritical rate p₀) :
    quadraticCentered p₀ ≠ 0 := by
  intro h0
  have hD := (hasDerivAt_quadraticObjective rate p₀ p₀).unique (hcrit p₀)
  rw [quadraticDataPartial_eq_zero p₀ h0,zero_add,euclideanCovector_apply_self] at hD
  have hn := (mul_eq_zero.mp hD).resolve_left (by positivity : 2*rate ≠ 0)
  have hsq := norm_sq_le_normSq p₀
  rw [hn] at hsq
  have hne := norm_pos_iff.mpr hp₀
  linarith only [hsq,sq_pos_of_pos hne]

theorem terminal_quadratic_nonzero_parameter {rate : ℝ} (hrate : 0 < rate)
    {p : ℝ → Params I G} {p₀ : Params I G} (hp₀ : p₀ ≠ 0)
    (hcrit : QuadraticCritical rate p₀) (hlim : Tendsto p atTop (𝓝 p₀)) (k : Key G) :
    Tendsto (fun t => quadraticWeight (p t) k) atTop (𝓝 (quadraticWeight p₀ k)) :=
  (quadraticWeight_continuousAt (nonzero_quadratic_critical_logits hrate hp₀ hcrit) k).tendsto.comp hlim

end
end MAIS.O5Regular
#print axioms MAIS.O5Regular.terminal_quadratic_nonzero_parameter
