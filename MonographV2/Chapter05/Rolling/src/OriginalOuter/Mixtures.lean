module

public import OriginalOuter.ExponentBudget

@[expose] public section
namespace MultiplicationBudget.OriginalOuter
open Finset ActivationBudget ActivationPartition WideWeightedActivation FourierSharing
noncomputable section

def muWeight (P : Finset ℕ) (_ : ℕ) : ℝ := 1/P.card

def mu (P : Finset ℕ) (t : ℝ) : ℂ := phi P (muWeight P) t

def alpha0 (g : ℕ) (G : ℕ → Finset ℕ) (i : ℕ) : ℝ :=
  ((G i).card:ℝ)/(sourceUnion g G).card

def alpha1 (g : ℕ) (G : ℕ → Finset ℕ) (L : ℕ → ℝ) (i : ℕ) : ℝ :=
  ((G i).card:ℝ)*logTwo (L i)/normalizer g G L

lemma mu_norm_bound (P : Finset ℕ) (t : ℝ) : ‖mu P t‖ ≤ 1 := by
  unfold mu phi muWeight
  apply (norm_sum_le ..).trans
  by_cases h : P.card = 0
  · simp [h]
  have hp : 0 < (P.card:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
  have he (z : ℕ) : ‖((1/(P.card:ℝ):ℝ):ℂ)*FrequencyPacking.phase (t*z)‖ = 1/(P.card:ℝ) := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),FrequencyPacking.phase_unit,mul_one]
  simp_rw [he,sum_const,nsmul_eq_mul]
  field_simp
  exact le_rfl

lemma mu_repr (P : Finset ℕ) (t : ℝ) :
    mu P t = (∑ z ∈ P, FrequencyPacking.phase (t*z))/(P.card:ℂ) := by
  unfold mu phi muWeight
  simp only [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_natCast]
  simp_rw [one_div,mul_comm ((P.card:ℂ)⁻¹),← Finset.sum_mul,div_eq_mul_inv]

lemma mu_card_mul (P : Finset ℕ) (hP : P.Nonempty) (t : ℝ) :
    (P.card:ℂ)*mu P t = ∑ z ∈ P, FrequencyPacking.phase (t*z) := by
  have hn : (P.card:ℂ) ≠ 0 := by exact_mod_cast (card_ne_zero.mpr hP)
  rw [mu_repr]
  field_simp

lemma alpha0_sum (g : ℕ) (G : ℕ → Finset ℕ)
    (hdis : (↑(range g) : Set ℕ).PairwiseDisjoint G) (hP : 0 < ((sourceUnion g G).card:ℝ)) :
    ∑ i ∈ range g, alpha0 g G i = 1 := by
  unfold alpha0
  rw [← sum_div]
  have h : (∑ i ∈ range g, ((G i).card:ℝ)) = (sourceUnion g G).card := by exact_mod_cast (source_count g G hdis).symm
  rw [h,div_self hP.ne']

lemma alpha1_sum (g : ℕ) (G : ℕ → Finset ℕ) (L : ℕ → ℝ) (hB : 0 < normalizer g G L) :
    ∑ i ∈ range g, alpha1 g G L i = 1 := by
  unfold alpha1
  rw [← sum_div]
  change normalizer g G L / normalizer g G L = 1
  rw [div_self hB.ne']

lemma source_mu (g : ℕ) (G : ℕ → Finset ℕ) (t : ℝ)
    (hdis : (↑(range g) : Set ℕ).PairwiseDisjoint G)
    (hG : ∀ i ∈ range g, (G i).Nonempty) :
    weighted (range g) (alpha0 g G) (fun i => mu (G i) t) = mu (sourceUnion g G) t := by
  unfold weighted alpha0
  have he : (∑ z ∈ sourceUnion g G, FrequencyPacking.phase (t*z)) =
      ∑ i ∈ range g, ∑ z ∈ G i, FrequencyPacking.phase (t*z) := sum_biUnion hdis
  rw [mu_repr,he]
  simp only [Complex.ofReal_div,Complex.ofReal_natCast]
  rw [sum_div]
  apply sum_congr rfl
  intro i hi
  rw [div_mul_eq_mul_div,mu_card_mul (G i) (hG i hi)]

lemma lambda_repr (g : ℕ) (G : ℕ → Finset ℕ) (L : ℕ → ℝ) (t : ℝ)
    (hG : ∀ i ∈ range g, (G i).Nonempty) :
    weighted (range g) (alpha1 g G L) (fun i => mu (G i) t) =
      phi (sourceUnion g G) (lambdaWeight g G L) t := by
  let P := sourceUnion g G
  let N := normalizer g G L
  unfold weighted alpha1 phi lambdaWeight
  simp only [Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_natCast]
  simp_rw [div_mul_eq_mul_div,← sum_div]
  congr 1
  simp only [sourceWeight,Complex.ofReal_sum,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  have hs : G i ⊆ P := fun z hz => mem_biUnion.mpr ⟨i,hi,hz⟩
  calc
    _ = (logTwo (L i):ℂ)*((G i).card:ℂ)*mu (G i) t := by ring
    _ = (logTwo (L i):ℂ)*(∑ z ∈ G i, FrequencyPacking.phase (t*z)) := by
      rw [mul_assoc,mu_card_mul (G i) (hG i hi)]
    _ = ∑ z ∈ P, if z∈G i then (logTwo (L i):ℂ)*FrequencyPacking.phase (t*z) else 0 := by
      rw [mul_sum,← sum_filter]
      have he : P.filter (fun z => z∈G i) = G i := by
        ext z
        simp only [mem_filter]
        exact ⟨And.right,fun hz => ⟨hs hz,hz⟩⟩
      rw [he]
    _ = _ := by
      apply sum_congr rfl
      intro z hz
      by_cases hh : z ∈ G i <;> simp [hh]

end
end MultiplicationBudget.OriginalOuter
