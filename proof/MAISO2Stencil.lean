module

public import MAISO2Extrapolate
public import MAISO2Tail

@[expose] public section

/-! A signed test places unit positive mass at the inaccessible bridge
point 1. The compensating masses are supported in [0,1/J]. -/
open Set MeasureTheory Filter
open scoped BigOperators Classical ENNReal Topology
namespace MAIS.O2.Radius
noncomputable section
variable {G : Type} [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
    {K : G → Type} [∀ i, Fintype (K i)] {Q I : Type} [Fintype I]
variable {ζ : ℝ} {n : ℕ} {g : Payoff Q K}


abbrev Sites (k : ℕ) := Option (Fin (k+1))

def site (J k : ℕ) : Sites k → ℝ
  | none => 1
  | some i => (i.val:ℝ)/((J*k:ℕ):ℝ)

def stencil {k : ℕ} (v : Fin (k+1) → ℝ) : Sites k → ℝ
  | none => 1
  | some i => -v i

def growth (J : ℕ) := (3:ℝ)^J
theorem growth_one (J : ℕ) : 1 ≤ growth J := one_le_pow₀ (by norm_num : (1:ℝ)≤3)

theorem site_range {J k : ℕ} (hJ : 0 < J) (hk : 0 < k) (i : Fin (k+1)) :
    site J k (some i) ∈ Icc (0:ℝ) (1/J) := by
  have hi : (i.val:ℝ) ≤ k := by exact_mod_cast Nat.le_of_lt_succ i.isLt
  rw [site]
  refine ⟨by positivity,?_⟩
  rw [Nat.cast_mul,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg J)]

theorem site_unit {J k : ℕ} (hJ : 0 < J) (hk : 0 < k) (i : Sites k) :
    site J k i ∈ Icc (0:ℝ) 1 := by
  rcases i with _|i
  · exact ⟨zero_le_one,le_rfl⟩
  obtain ⟨hl,hu⟩ := site_range hJ hk i
  exact ⟨hl,hu.trans (div_le_self zero_le_one (by exact_mod_cast hJ))⟩

theorem signed_sites {J k : ℕ} (hJ : 0 < J) (hk : 0 < k) :
    ∃ v : Fin (k+1) → ℝ, (∑ i, |v i|) ≤ growth J ^ k ∧ (∑ i, v i) = 1 ∧
      ∀ n, energy (stencil v) (fun i => site J k i/(2*growth J)) n ≤ 2*(1/4:ℝ)^k := by
  obtain ⟨v,hv,hm⟩ := extrapolateWeights k (J*k)
  rw [pow_mul] at hv
  refine ⟨v,hv,by simpa using hm 0 (Nat.zero_le _),?_⟩
  intro n
  refine tail_energy (growth_one J) _ _ ?_ ?_ ?_ n
  · rw [Fintype.sum_option]
    simp only [stencil,abs_neg,abs_one]
    unfold growth
    linarith [one_le_pow₀ (show (1:ℝ) ≤ 3^J from growth_one J) (n:=k)]
  · intro i
    obtain ⟨hl,hu⟩ := site_unit hJ hk i
    have hp : 0 < growth J := lt_of_lt_of_le zero_lt_one (growth_one J)
    rw [abs_of_nonneg (by positivity : 0 ≤ site J k i / (2*growth J))]
    exact div_le_div_of_nonneg_right hu (by positivity)
  · intro j hj
    have hM : ((J*k:ℕ):ℝ) ≠ 0 := by positivity
    rw [moment,Fintype.sum_option]
    simp only [stencil,site,div_pow,one_pow,one_mul,neg_mul,Finset.sum_neg_distrib]
    simp_rw [←mul_div_assoc,←Finset.sum_div]
    rw [hm j hj,div_self (pow_ne_zero _ hM)]
    ring

#print axioms signed_sites

end
end MAIS.O2.Radius
