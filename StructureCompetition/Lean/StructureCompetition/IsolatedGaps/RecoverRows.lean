module

public import StructureCompetition.IsolatedGaps.PhysicalColumns

/-! An explicit real independence test modulo the displayed twelve. -/
@[expose] public section
namespace StructureCompetition.IsolatedGaps
open PencilSelection Polynomial Submodule Module
open scoped Polynomial
noncomputable section

def combination (A : Fin 12 → ℝ[X]) (v : Twelve) := ∑ i : Fin 12, v i • A i

lemma combination_linear (A : Fin 12 → ℝ[X]) (v w : Twelve) (t : ℝ) :
    combination A (v+t • w) = combination A v + C t*combination A w := by
  simp only [combination,Pi.add_apply,Pi.smul_apply,add_smul,smul_eq_mul,
    Finset.sum_add_distrib,← smul_eq_C_mul,Finset.smul_sum,smul_smul]

lemma combination_zero (A : Fin 12 → ℝ[X]) : combination A 0 = 0 := by simp [combination]

lemma combination_mem {V : Reg} {A : Fin 12 → ℝ[X]} (h : ∀ i, A i ∈ V) (v : Twelve) :
    combination A v ∈ V :=
  V.sum_mem (fun i _ => V.smul_mem _ (h i))

theorem combined (l : Level) (σ : Side) (v : Twelve) :
    combination (certifiedColumn l σ) v =
      combination (wColumn l (witnessPrefix l σ)) v +
        seedQ l σ * combination (dColumn (witnessPrefix l σ)) v := by
  simp only [combination,real_column,smul_add,Finset.sum_add_distrib,Finset.mul_sum,mul_smul_comm]

theorem modulo_independent {l : Level} (hl : l ≠ .eight) (σ : Side)
    {v : Twelve} {q : ℝ[X]} (hd : q.natDegree ≤ l.degree)
    (he : q * seedD l σ + seedQ l σ * combination (dColumn (witnessPrefix l σ)) v
      + combination (wColumn l (witnessPrefix l σ)) v = 0) : v = 0 ∧ q = 0 := by
  have hv : v = 0 := by
    refine (all_certified l σ hl).independent hd ?_
    rw [← combination,combined,real_D]
    linear_combination he
  rw [hv,combination_zero,combination_zero,mul_zero,add_zero,add_zero] at he
  have hn : seedD l σ ≠ 0 := (seedD_block l σ).monic.ne_zero
  exact ⟨hv,(mul_eq_zero.mp he).resolve_right hn⟩

theorem row_recovery (l : Level) (σ : Side) (hl : l ≠ .eight) (j : Fin 12) :
    ∃ L : ℝ[X] →ₗ[ℝ] ℝ, (∀ p : ℝ[X], p.natDegree ≤ l.degree → L (p * seedD l σ) = 0) ∧
      ∀ i, L (certifiedColumn l σ i) = if i = j then 1 else 0 := by
  obtain ⟨w,m,hm,hc,hu⟩ := all_certified l σ hl j
  refine ⟨(m:ℝ)⁻¹ • lookup w,?_,?_⟩
  · intro p hp
    rw [← real_D,LinearMap.smul_apply,lookup_multiple hu hp,smul_zero]
  intro i
  rw [LinearMap.smul_apply,certifiedColumn,lookup_real,hc,smul_eq_mul]
  split
  · exact inv_mul_cancel₀ (by exact_mod_cast hm)
  rw [Int.cast_zero,mul_zero]

end

end StructureCompetition.IsolatedGaps
