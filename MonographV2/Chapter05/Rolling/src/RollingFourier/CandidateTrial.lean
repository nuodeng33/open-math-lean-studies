module
public import RollingFourier.Schedule
public import RollingFourier.RejectionEstimate
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
@[expose] public section
namespace MultiplicationBudget.RollingFourier
open Filter
noncomputable section

def poolSize (L K : ℝ) (j : ℕ) : ℕ := ⌈K*L^(1/(32*Real.sqrt (j:ℝ)))⌉₊

theorem candidate_floor_lower (L K θ : ℝ) (j near : ℕ)
    (hθ : 0 < θ) (hθ8 : θ ≤ 8) (hfloor : 2 ≤ L*K/(100*(j:ℝ)^2)) :
    θ*L*K/(1600*(j:ℝ)^2) ≤ (candidateCount (windowSize L K j) near θ:ℝ) := by
  have H := Nat.lt_floor_add_one (L*K/(100*(j:ℝ)^2))
  have H' : L*K/(100*(j:ℝ)^2)/2 ≤ (windowSize L K j:ℝ) := by
    unfold windowSize
    linarith
  have H'' := mul_le_mul_of_nonneg_left H' hθ.le
  have h := candidate_lower (windowSize L K j) near θ hθ8
  calc
    _ = θ*(L*K/(100*(j:ℝ)^2)/2)/8 := by ring
    _ ≤ θ*(windowSize L K j:ℝ)/8 := div_le_div_of_nonneg_right H'' (by norm_num)
    _ ≤ _ := h

theorem actual_candidate_probability (L K θ : ℝ) (j near W : ℕ)
    (hL : 0 < L) (hK : 0 < K) (hθ : 0 < θ) (hθ8 : θ ≤ 8) (hj : 0 < j)
    (hfloor : 2 ≤ L*K/(100*(j:ℝ)^2)) (hW : 0 < W)
    (hsize : 4*(W:ℝ) ≤ θ*L*K/(1600*(j:ℝ)^2)) :
    let N := candidateCount (windowSize L K j) near θ
    let α := 2*(W:ℝ)/(N:ℝ)
    0 < N ∧ 0 ≤ α ∧ α ≤ 1/2 ∧ α*(N:ℝ)=2*W := by
  dsimp only
  let N := candidateCount (windowSize L K j) near θ
  have hN : 0 < (N:ℝ) := (by positivity : 0 < θ*L*K/(1600*(j:ℝ)^2)).trans_le
    (candidate_floor_lower L K θ j near hθ hθ8 hfloor)
  have hs : 4*(W:ℝ) ≤ N := hsize.trans (candidate_floor_lower L K θ j near hθ hθ8 hfloor)
  refine ⟨by exact_mod_cast hN,by positivity,(div_le_iff₀ hN).2 (by linarith),?_⟩
  exact div_mul_cancel₀ _ hN.ne'

theorem actual_pool_upper (L K : ℝ) (j : ℕ) (hL : 1 ≤ L) (hK : 1 ≤ K) (hj : 0 < j) :
    (poolSize L K j:ℝ) ≤ 2*K*L^(1/32:ℝ) := by
  have hs : 1 ≤ Real.sqrt (j:ℝ) := by
    have h : (1:ℝ) ≤ j := by exact_mod_cast hj
    simpa using Real.sqrt_le_sqrt h
  have he : 1/(32*Real.sqrt (j:ℝ)) ≤ (1/32:ℝ) := by
    apply (div_le_iff₀ (by positivity)).2
    linarith
  have hp := Real.rpow_le_rpow_of_exponent_le hL he
  have hb : 1 ≤ K*L^(1/32:ℝ) := by
    have h := Real.one_le_rpow hL (by norm_num : (0:ℝ) ≤ 1/32)
    nlinarith
  have H := Nat.ceil_lt_add_one (show 0 ≤ K*L^(1/(32*Real.sqrt (j:ℝ))) by positivity)
  unfold poolSize
  linarith [mul_le_mul_of_nonneg_left hp (show 0 ≤ K by linarith)]

theorem candidate_size_from_power (L K θ : ℝ) (j : ℕ)
    (hL : 1 ≤ L) (hK : 1 ≤ K) (hj : 0 < j) (hθ : L^(-1/12:ℝ) ≤ θ)
    (hexp : 12800*(j:ℝ)^2 ≤ L^(85/96:ℝ)) :
    4*(poolSize L K j:ℝ) ≤ θ*L*K/(1600*(j:ℝ)^2) := by
  have hL0 : 0 < L := by linarith
  have hW := actual_pool_upper L K j hL hK hj
  have H := mul_le_mul_of_nonneg_right hexp (show 0 ≤ K*L^(1/32:ℝ) by positivity)
  have E : L^(85/96:ℝ)*L^(1/32:ℝ)=L^(-1/12:ℝ)*L := by
    rw [← Real.rpow_add hL0,show L^(-1/12:ℝ)*L=L^(-1/12:ℝ)*L^(1:ℝ) by rw [Real.rpow_one],← Real.rpow_add hL0]
    norm_num
  have hθ' := mul_le_mul_of_nonneg_right hθ (show 0 ≤ L*K by positivity)
  apply (le_div_iff₀ (by positivity)).2
  calc
    _ ≤ 12800*(j:ℝ)^2*(K*L^(1/32:ℝ)) := by
      have h := mul_le_mul_of_nonneg_right hW (show 0 ≤ 6400*(j:ℝ)^2 by positivity)
      nlinarith only [h]
    _ ≤ L^(85/96:ℝ)*(K*L^(1/32:ℝ)) := H
    _ = L^(-1/12:ℝ)*L*K := by rw [mul_left_comm _ K, E]; ring
    _ ≤ _ := by nlinarith only [hθ']

theorem eventual_candidate_power : ∀ᶠ L : ℝ in atTop,
    ∀ j : ℕ, (j:ℝ) ≤ 3*(Real.log L/Real.log 2) →
       12800*(j:ℝ)^2 ≤ L^(85/96:ℝ) := by
  have hc : 0 < Real.log 2/1000 := by positivity [Real.log_pos (by norm_num : 1 < (2:ℝ))]
  have H := (isLittleO_log_rpow_atTop (r := (85/192:ℝ)) (by norm_num)).bound hc
  filter_upwards [eventually_gt_atTop (1:ℝ),H] with L hL hlog j hj
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hln : 0 < Real.log L := Real.log_pos hL
  have hlog' : Real.log L ≤ (Real.log 2/1000)*L^(85/192:ℝ) := by
    simpa [Real.norm_eq_abs,abs_of_nonneg hln.le,abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ L) _)] using hlog
  have hdiv : Real.log L/Real.log 2 ≤ L^(85/192:ℝ)/1000 := by
    apply (div_le_iff₀ hl2).2
    linarith
  have hj' : (j:ℝ) ≤ 3*(L^(85/192:ℝ)/1000) := hj.trans (mul_le_mul_of_nonneg_left hdiv (by norm_num))
  have HS := pow_le_pow_left₀ (show (0:ℝ) ≤ j by positivity) hj' 2
  have hp : (L^(85/192:ℝ))^2=L^(85/96:ℝ) := by
    rw [← Real.rpow_mul_natCast (by linarith : 0 ≤ L)]; norm_num
  have hnon : 0 ≤ L^(85/96:ℝ) := by positivity
  nlinarith only [HS,hp,hnon]
end
end MultiplicationBudget.RollingFourier
