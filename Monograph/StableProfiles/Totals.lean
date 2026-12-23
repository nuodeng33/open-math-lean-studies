module

public import StableProfiles.Future

@[expose] public section
namespace MultiplicationBudget.StableProfiles
open ReverseBounds LocalFlags Finset MeasureTheory
noncomputable section

namespace Sample

def field (P : Sample) (t : ℝ) := ∑ i ∈ P.s, (P.g i).ρ t
def rims (P : Sample) (t : ℝ) := ∑ i ∈ P.s, (P.g i).rim t
def costSum (P : Sample) := ∑ i ∈ P.s, P.c i
def slackSum (P : Sample) := ∑ i ∈ P.s, P.S i
def heightSum (P : Sample) := ∑ i ∈ P.s, (P.g i).h

variable (P : Sample)

lemma total_integral : Integrable P.field := integrable_finsetSum _ fun i _ => (P.g i).int
lemma rims_integral : Integrable P.rims := integrable_finsetSum _ fun i _ => (P.g i).rim_int
lemma field_pos (t : ℝ) : 0 ≤ P.field t := sum_nonneg fun _ _ => (Row.bounds ..).1
lemma rims_pos (t : ℝ) : 0 ≤ P.rims t := sum_nonneg fun _ _ => (Row.rim_bounds ..).1
lemma rims_le (t : ℝ) : P.rims t ≤ P.field t :=
  sum_le_sum fun _ _ => Row.rim_le ..

lemma mass : ∫ t, P.field t = P.N := by
  unfold field
  rw [integral_finsetSum _ (fun i _ => (P.g i).int)]
  simp [Row.unit,N]

lemma rims_mass : ∫ t, P.rims t = P.heightSum/32 := by
  unfold rims
  rw [integral_finsetSum _ (fun i _ => (P.g i).rim_int)]
  simp_rw [Row.rim_area,←sum_div,heightSum]

lemma square_eq (f : Row → ℝ → ℝ)
    (h : ∀ p q, Integrable (fun t => f p t*f q t)) :
    Integrable (fun t => (∑ i ∈ P.s, f (P.g i) t)^2) ∧
    ∫ t, (∑ i ∈ P.s, f (P.g i) t)^2 =
      ∑ i ∈ P.s, ∑ j ∈ P.s, overlap (f (P.g i)) (f (P.g j)) := by
  have inner (i : ℕ) : Integrable
      (fun t => ∑ j ∈ P.s, f (P.g i) t * f (P.g j) t) :=
    integrable_finsetSum _ (fun _ _ => h ..)
  simp only [sq,sum_mul]
  simp only [mul_sum]
  refine ⟨integrable_finsetSum _ (fun _ _ => inner _),?_⟩
  rw [integral_finsetSum _ (fun _ _ => inner _)]
  exact sum_congr rfl fun _ _ => integral_finsetSum _ (fun _ _ => h ..)

lemma field_sq : Integrable (fun t => P.field t ^ 2) :=
  (P.square_eq Row.ρ (fun p q => p.density.product _ q.int)).1

lemma rims_sq : Integrable (fun t => P.rims t ^ 2) :=
  (P.square_eq Row.rim Row.rim_pair).1

lemma slackSum_nonneg : 0 ≤ P.slackSum := sum_nonneg fun _ hi => P.slack hi

lemma budget :
    P.slackSum ≤ P.costSum+P.N-∫ t, P.field t ^ 2 := by
  have identity : ∫ t, P.field t ^ 2 =
      ∑ i ∈ P.s, ∑ j ∈ P.s, (P.g i).E (P.g j) :=
    (P.square_eq Row.ρ (fun p q => p.density.product _ q.int)).2
  rw [identity,P.to_double (fun i j => (P.g i).E (P.g j)) (fun _ _ => Row.flip ..)]
  have cap : ∑ i ∈ P.s, (P.g i).E (P.g i) ≤ P.N := by
    simpa [N] using (sum_le_sum (s := P.s) (f := fun i => (P.g i).E (P.g i))
      (g := fun _ => (1:ℝ)) (fun _ _ => Row.E_le ..))
  unfold slackSum S costSum
  rw [sum_sub_distrib,←mul_sum]
  linarith only [cap]

lemma rim_budget : ∫ t, P.rims t ^ 2 ≤ P.N + P.slackSum := by
  have identity : ∫ t, P.rims t ^ 2 =
      ∑ i ∈ P.s, ∑ j ∈ P.s, (P.g i).G (P.g j) :=
    (P.square_eq Row.rim Row.rim_pair).2
  rw [identity,P.to_double (fun i j => (P.g i).G (P.g j)) (fun _ _ => Row.G_flip ..),mul_sum]
  apply add_le_add
  · have cap (i) : (P.g i).G (P.g i) ≤ 1 := by
      linarith only [(P.g i).G_le (P.g i),(P.g i).height_le]
    simpa [N] using sum_le_sum (s := P.s) (fun i _ => cap i)
  exact sum_le_sum fun _ hi => P.rim_bound hi

end Sample

end
end MultiplicationBudget.StableProfiles
