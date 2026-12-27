import SevenCellBoundsActual
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.BigOperators
open Polynomial
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 2000000

/-- Actual source translation. For the even block a=1, Δ=0, D=20;
for the odd block multiplied by γ, a=γ, Δ=Y39-20cγ, D=18. -/
def sevenTranslatedBlock (D : ℕ) (v : ℕ→ℝ) (a c δ : ℝ) : Polynomial ℝ :=
  (∑ l∈Finset.range (D+1), C (v l)*(X+C (-c))^l) +
  C (a*(D+2:ℕ)*c+δ)*(X+C (-c))^(D+1) + C a*(X+C (-c))^(D+2)

def sevenHigherRows (D i : ℕ) : Finset ℕ := (Finset.range (D+1)).filter (fun l=>i<l)

def sevenTranslatedShift (D i : ℕ) (v : ℕ→ℝ) (a c δ : ℝ) : ℝ :=
  (∑ l∈sevenHigherRows D i, v l*(Nat.choose l i:ℝ)*(-c)^(l-i)) -
  a*((D+1-i:ℕ):ℝ)*(Nat.choose (D+2) i:ℝ)*(-c)^(D+2-i) +
  δ*(Nat.choose (D+1) i:ℝ)*(-c)^(D+1-i)

/-- The translated coefficient is the current raw coordinate plus a shift
that only involves strictly higher raw coordinates and the two high rows. -/
theorem sevenTranslatedBlock_coeff (D i : ℕ) (v : ℕ→ℝ) (a c δ : ℝ) (hi : i≤D) :
    (sevenTranslatedBlock D v a c δ).coeff i = v i + sevenTranslatedShift D i v a c δ := by
  unfold sevenTranslatedBlock sevenTranslatedShift
  rw [coeff_add,coeff_add,finsetSum_coeff,coeff_C_mul,coeff_X_add_C_pow,coeff_C_mul,coeff_X_add_C_pow]
  simp only [coeff_C_mul,coeff_X_add_C_pow]
  have hsub : insert i (sevenHigherRows D i) ⊆ Finset.range (D+1) := by
    intro l hl
    rcases Finset.mem_insert.mp hl with he | hm
    · subst l; exact Finset.mem_range.mpr (by omega)
    · exact (Finset.mem_filter.mp hm).1
  have hsum : (∑ l∈Finset.range (D+1), v l*(Nat.choose l i:ℝ)*(-c)^(l-i)) =
      v i + ∑ l∈sevenHigherRows D i, v l*(Nat.choose l i:ℝ)*(-c)^(l-i) := by
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_insert]
      · simp
      · simp [sevenHigherRows]
    · intro l hl hnot
      have hlt : l < i := by
        by_contra hn
        have hle : i ≤ l := by omega
        rcases eq_or_lt_of_le hle with he|hh
        · exact hnot (Finset.mem_insert.mpr (Or.inl he.symm))
        · exact hnot (Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨hl,hh⟩)))
      simp [Nat.choose_eq_zero_of_lt hlt]
  have hcomm : (∑ l∈Finset.range (D+1), v l*((-c)^(l-i)*(Nat.choose l i:ℝ))) =
      ∑ l∈Finset.range (D+1), v l*(Nat.choose l i:ℝ)*(-c)^(l-i) := by
    apply Finset.sum_congr rfl
    intro l _
    ring
  rw [hcomm,hsum]
  have hc : (Nat.choose (D+1) i:ℝ)*(D+2:ℕ) =
      (Nat.choose (D+2) i:ℝ)*(D+2-i:ℕ) := by
    exact_mod_cast Nat.choose_mul_succ_eq (D+1) i
  have hpow : D+2-i=D+1-i+1 := by omega
  rw [hpow,pow_succ]
  have hcast : ((D+2-i:ℕ):ℝ)=((D+1-i:ℕ):ℝ)+1 := by rw [hpow,Nat.cast_add,Nat.cast_one]
  rw [hcast] at hc
  linear_combination a*c*(-c)^(D+1-i)*hc

/-- Uniform bound on the actual signed shift. This is exactly the
conditional-test binomial majorant, not a sample of its inputs. -/
theorem sevenTranslatedShift_abs (D i : ℕ) (v : ℕ→ℝ) (a c δ b : ℝ)
    (hc : |c|≤b) (hv : ∀ l∈sevenHigherRows D i, |v l|≤1) :
    |sevenTranslatedShift D i v a c δ| ≤
    (∑ l∈sevenHigherRows D i, (Nat.choose l i:ℝ)*b^(l-i)) +
      |a| *((D+1-i:ℕ):ℝ)*(Nat.choose (D+2) i:ℝ)*b^(D+2-i) +
      |δ| *(Nat.choose (D+1) i:ℝ)*b^(D+1-i) := by
  have hs : |∑ l∈sevenHigherRows D i, v l*(Nat.choose l i:ℝ)*(-c)^(l-i)| ≤
      ∑ l∈sevenHigherRows D i, (Nat.choose l i:ℝ)*b^(l-i) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    apply Finset.sum_le_sum
    intro l hl
    rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : 0≤(Nat.choose l i:ℝ)),abs_pow,abs_neg]
    have hh := mul_le_mul (mul_le_mul_of_nonneg_right (hv l hl) (by positivity : 0≤(Nat.choose l i:ℝ)))
      (pow_le_pow_left₀ (abs_nonneg c) hc (l-i)) (pow_nonneg (abs_nonneg c) _) (by positivity : 0≤1*(Nat.choose l i:ℝ))
    simpa only [one_mul] using hh
  have ha : |a*((D+1-i:ℕ):ℝ)*(Nat.choose (D+2) i:ℝ)*(-c)^(D+2-i)| ≤
      |a| *((D+1-i:ℕ):ℝ)*(Nat.choose (D+2) i:ℝ)*b^(D+2-i) := by
    rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (by positivity : 0≤((D+1-i:ℕ):ℝ)),
      abs_of_nonneg (by positivity : 0≤(Nat.choose (D+2) i:ℝ)),abs_pow,abs_neg]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg c) hc _) (by positivity)
  have hd : |δ*(Nat.choose (D+1) i:ℝ)*(-c)^(D+1-i)| ≤
      |δ| *(Nat.choose (D+1) i:ℝ)*b^(D+1-i) := by
    rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : 0≤(Nat.choose (D+1) i:ℝ)),abs_pow,abs_neg]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg c) hc _) (by positivity)
  unfold sevenTranslatedShift
  exact (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add hs ha)) hd)

#print axioms sevenTranslatedBlock_coeff
#print axioms sevenTranslatedShift_abs
end
end ChapterSixVolume
