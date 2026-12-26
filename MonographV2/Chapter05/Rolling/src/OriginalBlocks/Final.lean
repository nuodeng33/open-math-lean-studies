module

public import OriginalBlocks.Main

@[expose] public section
namespace MultiplicationBudget.OriginalBlocks
open Finset MeasureTheory ActivationBudget ActivationPartition OriginalOuter
noncomputable section

lemma logTwo_ge_four {n : ℝ} (hn : 16 ≤ n) : 4 ≤ logTwo n := by
  have h : logTwo (16:ℝ) = 4 := by
    have h' := logTwo_pow_mul 1 (by norm_num : (0:ℝ)<1) 4
    rw [show (2:ℝ)^4*1 = 16 by norm_num,show logTwo 1 = 0 by simp [logTwo],add_zero] at h'
    exact h'
  rw [← h]
  exact (logTwo_le_iff (by norm_num : (0:ℝ)<16) (by linarith)).mpr hn

lemma outer_error (n P : ℝ) (hn : 16 ≤ n) (hp : n/2 ≤ P) :
    2*Real.exp (-(q0 P (n/logTwo n):ℝ)) ≤
      (logTwo n/P)*(2:ℝ)^(-2*logTwo n) := by
  let t := logTwo n
  let q := q0 P (n/t)
  have hn0 : 0 < n := by linarith
  have ht4 : 4 ≤ t := logTwo_ge_four hn
  have ht : 0 < t := by linarith
  have hP : 0 < P := by linarith
  have hr : 1/2 ≤ P/n := by
    apply (le_div_iff₀ hn0).mpr
    linarith
  have hlogP : Real.log P ≤ t+P/n-1 := by
    have h := Real.log_le_sub_one_of_pos (x:=P/n) (by positivity)
    have he : Real.log P = Real.log n + Real.log (P/n) := by
      rw [← Real.log_mul hn0.ne' (by positivity)]
      congr 1
      field_simp
    have ht' : Real.log n = t*Real.log 2 := by
      unfold t logTwo
      field_simp [show Real.log 2 ≠ 0 by linarith [log_two_bounds.1]]
    rw [he,ht']
    have hmul := mul_le_mul_of_nonneg_left log_two_bounds.2.le ht.le
    linarith
  have hlnT : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
  have hq : (2:ℝ)^64*P/(n/t) ≤ (q:ℝ) := Nat.le_ceil _
  have hq' : 8*t*(P/n) ≤ (q:ℝ) := by
    refine le_trans ?_ hq
    rw [show (2:ℝ)^64*P/(n/t) = (2:ℝ)^64*(t*(P/n)) by field_simp]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have h3 : 3*t+P/n ≤ 8*t*(P/n) := by
    have h₁ := mul_le_mul_of_nonneg_left hr (show 0 ≤ 6*t by positivity)
    have h₂ := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ 2*t by linarith) (show 0 ≤ P/n by positivity)
    linarith
  have hb : Real.log 2 - (q:ℝ) ≤ Real.log (t/P)+Real.log 2*(-2*t) := by
    rw [Real.log_div ht.ne' hP.ne']
    have hmul := mul_le_mul_of_nonneg_right log_two_bounds.2.le ht.le
    linarith [log_two_bounds.2]
  calc
    _ = Real.exp (Real.log 2-(q:ℝ)) := by
      change 2*Real.exp (-(q:ℝ)) = _
      rw [sub_eq_add_neg,Real.exp_add,Real.exp_log (by norm_num : (0:ℝ)<2)]
    _ ≤ Real.exp (Real.log (t/P)+Real.log 2*(-2*t)) := Real.exp_le_exp.mpr hb
    _ = _ := by
      rw [Real.exp_add,Real.exp_log (by positivity : 0<t/P),Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]

lemma target_cap (P : Finset ℕ) (t : ℝ) : target P t ≤ 2*t := by
  classical
  unfold target
  apply min'_le
  unfold targetCosts
  exact mem_insert_self _ _

/-- Full original WEIGHTED-FOURIER inequality (1), with actual disjoint
positive-integer sources read from smallest to largest (the original first
source is the largest, hence index g−1), exact original n/t/K, weighted
mixtures, q0/q1, real interval geometry, T_* and sorted-block exposure. -/
theorem weighted_fourier (g : ℕ) (G : ℕ → Finset ℕ) (L h : ℕ → ℝ) (n : ℝ)
    (hd : (↑(range g) : Set ℕ).PairwiseDisjoint G)
    (hn : 16 ≤ n) (hP : n/2 ≤ ((sourceUnion g G).card:ℝ))
    (hpos : ∀ z ∈ sourceUnion g G, 0 < z)
    (hbase : 2 ≤ L 0) (hstep : ∀ i, i+1 < g → (3/2:ℝ)*L i ≤ L (i+1))
    (hsize : ∀ i ∈ range g, L i*(n/logTwo n)/2 ≤ ((G i).card:ℝ) ∧
      ((G i).card:ℝ) ≤ 2*L i*(n/logTwo n))
    (hh : ∀ i ∈ range g, (2:ℝ)^71*L i*logTwo (L i) ≤ h i) :
    (∫ t in Set.Icc (0:ℝ) 1, sharedProduct g G h t) ≤
      (2:ℝ)^62*(logTwo n/(sourceUnion g G).card)*(2:ℝ)^(-target (sourceUnion g G) (logTwo n)) := by
  let P := sourceUnion g G
  let t := logTwo n
  let K := n/t
  let T := target P t
  have hn0 : 0 < n := by linarith
  have ht4 : 4 ≤ t := logTwo_ge_four hn
  have ht : 0 < t := by linarith
  have hK : 0 < K := div_pos hn0 ht
  have hp : 0 < (P.card:ℝ) := by change 0 < ((sourceUnion g G).card:ℝ); linarith
  have hKP : K ≤ (P.card:ℝ) := by
    change n/t ≤ (P.card:ℝ)
    apply (div_le_iff₀ ht).mpr
    have hmul := mul_le_mul_of_nonneg_left (show (2:ℝ) ≤ t by linarith) hp.le
    change n/2 ≤ (P.card:ℝ) at hP
    linarith
  have hL : ∀ i ∈ range g, 2 ≤ L i := by
    intro i hi
    have hl := source_lower L g hbase hstep i (mem_range.mp hi)
    have hh := one_le_pow₀ (by norm_num : (1:ℝ) ≤ (3/2)) (n:=i)
    linarith
  have hG : ∀ i ∈ range g, (G i).Nonempty := by
    intro i hi
    have hpos' : 0 < L i*K/2 := by
      exact div_pos (mul_pos (by linarith [hL i hi]) hK) (by norm_num)
    exact card_pos.mp (Nat.cast_pos.mp (hpos'.trans_le (hsize i hi).1))
  let b : ℝ := (4/3:ℝ)*(t/P.card)*(2:ℝ)^(61-T)
  have hcap : ∀ a, outerAtom g G L K a ≤ b :=
    fun a => original_atom_cap g G L n a hd hn hP hpos hbase hstep (fun i hi => (hsize i hi).2)
  have h := integral_product_le_atom g G L h K b hd hG hK hKP hL (fun i hi => (hsize i hi).2) hh hcap
  have he := outer_error n P.card hn hP
  have hT : T ≤ 2*t := target_cap P t
  have h' : (2:ℝ)*Real.exp (-(q0 P.card K:ℝ)) ≤ (t/P.card)*(2:ℝ)^(-T) :=
    he.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) (by positivity))
  change _ ≤ (2:ℝ)^62*(t/P.card)*(2:ℝ)^(-T)
  calc
    _ ≤ b+2*Real.exp (-(q0 P.card K:ℝ)) := h
    _ ≤ b+(t/P.card)*(2:ℝ)^(-T) := add_le_add le_rfl h'
    _ = ((4/3:ℝ)*(2:ℝ)^61+1)*(t/P.card)*(2:ℝ)^(-T) := by
      unfold b
      rw [sub_eq_add_neg,Real.rpow_add (by norm_num : (0:ℝ)<2)]
      norm_num
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (by positivity)

end
end MultiplicationBudget.OriginalBlocks
