module

public import MAISO6Construction
public import MAISO6Local
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-! Compare the original normalized squared counting loss with output
sup-norm tubes. No Euclidean formula is assumed for the Pi-space norm. -/
namespace MAIS.O6
noncomputable section
open MeasureTheory Filter Topology Module Metric Set MAIS.O6Noncancelling
open scoped NNReal ENNReal
variable {p : ℕ} {J : Type} [Fintype J]

def sumSquares (z : Output p) := ∑ a, ∑ b, ∑ c, (z a b c)^2
def loss [NeZero p] (w : Params J p) :=
  sumSquares (output w - target) / (((2 : ℕ) : ℝ) * (p:ℝ)^2)

theorem output_dim (p : ℕ) : finrank ℝ (Output p) = p^3 := by
  simp [Output,Module.finrank_pi_fintype]
  ring

theorem sumSquares_upper (z : Output p) :
    sumSquares z ≤ (p:ℝ)^3 * ‖z‖^2 := by
  have he (a b c : Fin p) : (z a b c)^2 ≤ ‖z‖^2 := by
    rw [← sq_abs,← Real.norm_eq_abs]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm (z a b) c).trans
      ((norm_le_pi_norm (z a) b).trans (norm_le_pi_norm z a))) _
  refine (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
    Finset.sum_le_sum fun c _ => he a b c).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem sumSquares_lower (z : Output p) (a b c : Fin p) : (z a b c)^2 ≤ sumSquares z := by
  have he (f : Fin p → ℝ) (hf : ∀ i, 0 ≤ f i) (j : Fin p) : f j ≤ ∑ i, f i :=
    Finset.single_le_sum (fun i _ => hf i) (Finset.mem_univ j)
  exact (he (fun k => (z a b k)^2) (fun _ => sq_nonneg _) c).trans
    ((he (fun j => ∑ k, (z a j k)^2) (fun _ => by positivity) b).trans
      (he (fun i => ∑ j, ∑ k, (z i j k)^2) (fun _ => by positivity) a))

theorem approach {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ => c * √t) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · have ht : Continuous (fun t : ℝ => c * √t) := by fun_prop
    simpa using (ht.continuousWithinAt (x:=(0:ℝ)) (s:=Ioi (0:ℝ))).tendsto
  · filter_upwards [eventually_mem_nhdsWithin] with t ht
    exact mul_pos hc (Real.sqrt_pos.mpr ht)

theorem sqrt_scale (p : ℕ) (c : ℝ) {ε : ℝ} (he : 0 < ε) :
    (c * √ε) ^ finrank ℝ (Output p) = c ^ (p^3) * ε ^ ((p:ℝ)^3/2) := by
  rw [output_dim,mul_pow,Real.sqrt_eq_rpow,← Real.rpow_mul_natCast he.le]
  push_cast
  congr 2
  ring

variable [NeZero p]

theorem loss_of_near {w : Params J p} {ε : ℝ} (he : 0 < ε)
    (h : ‖output w - target‖ < (p:ℝ)⁻¹ * √ε) : loss w < ε := by
  have hp : 1 ≤ (p:ℝ) := by exact_mod_cast (NeZero.one_le : 1 ≤ p)
  unfold loss
  apply (div_lt_iff₀ (by positivity : 0 < 2 * (p:ℝ)^2)).mpr
  refine (sumSquares_upper _).trans_lt ?_
  calc
    _ ≤ (p:ℝ)^3 * ((p:ℝ)⁻¹ * √ε)^2 := by gcongr
    _ = (p:ℝ)*ε := by rw [mul_pow,Real.sq_sqrt he.le];field_simp
    _ < ε * (2*(p:ℝ)^2) := by
      rw [mul_comm]
      exact mul_lt_mul_of_pos_left (by nlinarith) he

theorem near_of_loss {w : Params J p} {ε : ℝ} (he : 0 < ε) (h : loss w < ε) :
    ‖output w - target‖ < (2*(p:ℝ)) * √ε := by
  have pp : 0 < (p:ℝ) := by exact_mod_cast (NeZero.pos p)
  have hp : 0 < 2*(p:ℝ) * √ε := by positivity
  simp only [pi_norm_lt_iff hp,Real.norm_eq_abs]
  intro a b c
  have hs := (sumSquares_lower (output w - target) a b c).trans_lt
    ((div_lt_iff₀ (by positivity : 0 < 2 * (p:ℝ)^2)).mp h)
  by_contra! ho
  have hb := pow_le_pow_left₀ hp.le ho 2
  rw [sq_abs,mul_pow,Real.sq_sqrt he.le] at hb
  nlinarith [mul_nonneg he.le (sq_nonneg (p:ℝ))]

#print axioms near_of_loss
#print axioms loss_of_near
end
end MAIS.O6
