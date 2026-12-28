module

public import ActivationBudget.SourceSeries
public import ActivationGeometry.Length

@[expose] public section
namespace MultiplicationBudget.ActivationBudget
open Finset WeightedActivation ActivationGrowth ActivationGeometry
noncomputable section

def thick (U : Finset ℕ) (B : ℕ → ℝ) (P t : ℝ) : Finset ℕ :=
  U.filter fun k => P/(100*t) ≤ B k

lemma thick_subset (U : Finset ℕ) (B : ℕ → ℝ) (P t : ℝ) : thick U B P t ⊆ U :=
  fun _ hk => (mem_filter.mp hk).1

lemma remote_rate (I : Finset ℕ) (m L : ℕ → ℝ) (K P t B r : ℝ)
    (hK : 0 < K) (hP : 0 < P) (_ht : 0 < t) (hPK : K*t ≤ 2*P)
    (hm : ∀ i ∈ I, 0 ≤ m i) (hmB : ∑ i ∈ I, m i = B)
    (hL : ∀ i ∈ I, 2 ≤ L i)
    (hr : (65536/K)*(∑ i ∈ I, m i * logTwo (L i)) ≤ r) :
    32768*(t*B/P) ≤ r := by
  have hn : 0 ≤ B := hmB ▸ sum_nonneg hm
  have hsum : B ≤ ∑ i ∈ I, m i*logTwo (L i) := by
    rw [← hmB]
    exact sum_le_sum fun i hi => by
      simpa using mul_le_mul_of_nonneg_left (logTwo_ge_one (hL i hi)) (hm i hi)
  have hcoef : (32768*t)/P ≤ 65536/K := by
    apply (div_le_div_iff₀ hP hK).mpr
    nlinarith
  calc
    _ = ((32768*t)/P)*B := by ring
    _ ≤ (65536/K)*B := mul_le_mul_of_nonneg_right hcoef hn
    _ ≤ _ := (mul_le_mul_of_nonneg_left hsum (by positivity)).trans hr

/-- The first probability-price bound after the numerical rate estimates.
All source and bucket mass assumptions and the rate bound (5) remain explicit. -/
theorem section4_budget (U : Finset ℕ) (g : ℕ) (L Pi B r : ℕ → ℝ)
    (m : ℕ → ℕ → ℝ) (K P t : ℝ)
    (hK : 0 < K) (hP : 0 < P) (ht : 0 < t) (hPK : K*t ≤ 2*P)
    (hbase : 2 ≤ L 0)
    (hstep : ∀ j, j+1 < g → (3/2:ℝ)*L j ≤ L (j+1))
    (hPi : ∀ i ∈ range g, Pi i ≤ 2*L i*K)
    (hm : ∀ i ∈ range g, ∀ k ∈ U, 0 ≤ m i k)
    (hmB : ∀ k ∈ U, ∑ i ∈ range g, m i k = B k)
    (hMass : ∀ i ∈ range g, ∑ k ∈ U, m i k ≤ Pi i)
    (hr : ∀ k ∈ U, (65536/K)*(∑ i ∈ range g, m i k*logTwo (L i)) ≤ r k) :
    sizePrice r U length ≤ (2:ℝ)^(1-length (thick U B P t) -
        8*(∑ k ∈ realRemote U (thick U B P t), t*B k/P)) := by
  classical
  let H := thick U B P t
  let R := realRemote U H
  have hH : H ⊆ U := thick_subset U B P t
  have hR : R ⊆ U := by
    change realRemote U H ⊆ U
    rw [realRemote_eq]
    exact remote_subset U H
  have hL : ∀ i ∈ range g, 2 ≤ L i := by
    intro i hi
    have h := source_lower L g hbase hstep i (mem_range.mp hi)
    have hh := one_le_pow₀ (by norm_num : (1:ℝ) ≤ (3/2)) (n:=i)
    linarith
  have hB0 : ∀ k ∈ U, 0 ≤ B k := fun k hk => (hmB k hk) ▸ sum_nonneg (fun i hi => hm i hi k hk)
  have hB : ∀ k ∈ H, K/200 ≤ B k := by
    intro k hk
    have h₁ := (mem_filter.mp hk).2
    have h₂ : K/200 ≤ P/(100*t) := by
      apply (div_le_div_iff₀ (by norm_num : (0:ℝ) < 200) (by positivity)).mpr
      nlinarith
    exact h₂.trans h₁
  have hJ : ∀ k ∈ H, off r k ≤ ∑ i ∈ range g, (m i k/B k)*(L i)^(-300:ℝ) := by
    intro k hk
    exact thick_bucket (range g) L (fun i => m i k) K (B k) (r k) hK (hB k hk)
      (fun i hi => hm i hi k (hH hk)) (hmB k (hH hk)) hL (hr k (hH hk))
  have hMass' : ∀ i ∈ range g, ∑ k ∈ H, m i k ≤ Pi i := by
    intro i hi
    exact (sum_le_sum_of_subset_of_nonneg hH (fun k hk _ => hm i hi k hk)).trans (hMass i hi)
  have hS := thick_sum (range g) H L Pi B r m K hK hL hPi hB
    (fun i hi k hk => hm i hi k (hH hk)) hMass' hJ
  have hT := thick_exponent H r (hS.trans (mul_le_mul_of_nonneg_left (source_series L g hbase hstep) (by norm_num)))
  have hrate : ∀ k ∈ U, 32768*(t*B k/P) ≤ r k := by
    intro k hk
    exact remote_rate (range g) (fun i => m i k) L K P t (B k) (r k)
      hK hP ht hPK (fun i hi => hm i hi k hk) (hmB k hk) hL (hr k hk)
  have hr0 : ∀ k ∈ U, 0 ≤ r k := by
    intro k hk
    exact (mul_nonneg (by norm_num : (0:ℝ) ≤ 32768) (div_nonneg (mul_nonneg ht.le (hB0 k hk)) hP.le)).trans (hrate k hk)
  have hsmall : ∀ k ∈ R, t*B k/P ≤ 1/100 := by
    intro k hk
    have hk' : k ∈ U \ H := (mem_filter.mp hk).1
    have hn : k ∉ H := (mem_sdiff.mp hk').2
    have hle : B k ≤ P/(100*t) := le_of_lt (lt_of_not_ge (fun h => hn (mem_filter.mpr ⟨hR hk,h⟩)))
    apply (div_le_iff₀ hP).mpr
    have hm := (le_div_iff₀ (by positivity : 0 < 100*t)).mp hle
    linarith
  have hD := remote_decay R r (fun k => t*B k/P)
    (fun k hk => div_nonneg (mul_nonneg ht.le (hB0 k (hR hk))) hP.le)
    hsmall (fun k hk => hrate k (hR hk))
  have hp := section4_length_price r hH hr0
  change sizePrice r U length ≤ (2:ℝ)^(1-length H-8*(∑ k ∈ R, t*B k/P))
  calc
    _ ≤ (2:ℝ)^(-length H)*Real.exp ((2:ℝ)^19*(∑ k ∈ H, off r k) -
        (1-(2:ℝ)^(-(1/3:ℝ)))*(∑ k ∈ R, on r k)) := hp
    _ = (2:ℝ)^(-length H)*(Real.exp ((2:ℝ)^19*(∑ k ∈ H, off r k)) *
        Real.exp (-(1-(2:ℝ)^(-(1/3:ℝ)))*(∑ k ∈ R, on r k))) := by
      rw [sub_eq_add_neg,Real.exp_add,neg_mul]
    _ ≤ (2:ℝ)^(-length H)*(2*((2:ℝ)^(-8*(∑ k ∈ R, t*B k/P)))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul hT.le hD (by positivity) (by norm_num)
    _ = _ := by
      have he : (2:ℝ)*(2:ℝ)^(-8*(∑ k ∈ R, t*B k/P)) =
          (2:ℝ)^(1-8*(∑ k ∈ R, t*B k/P)) := by
        rw [show 1-8*(∑ k ∈ R, t*B k/P) = 1+(-8*(∑ k ∈ R, t*B k/P)) by ring,
          Real.rpow_add (by norm_num : (0:ℝ) < 2),Real.rpow_one]
      rw [he,← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
      congr 1
      ring

end
end MultiplicationBudget.ActivationBudget
