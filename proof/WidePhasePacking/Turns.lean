module

public import ActivationGeometry.Length
public import FrequencyPacking.Main

@[expose] public section
namespace MultiplicationBudget.WidePhasePacking
open Finset
noncomputable section

/-- Original angular turns tolerance 2^-24, not the old chord radius. -/
def tau : ℝ := ((2:ℝ)^24)⁻¹

def near (theta x : ℝ) : Prop := ∃ n : ℤ, |x-theta-(n:ℝ)| ≤ tau

def good (w : ℕ → ℝ) (theta : ℝ) (B : Finset ℕ) (x : ℝ) : Prop :=
  ∃ S ⊆ B, (∑ z ∈ B, w z) < 2*∑ z ∈ S, w z ∧
    ∀ z ∈ S, near theta (x*z)

lemma common {B : Finset ℕ} {w : ℕ → ℝ} {theta x y : ℝ}
    (pos : ∀ z ∈ B, 0 ≤ w z) (hx : good w theta B x) (hy : good w theta B y) :
    ∃ z ∈ B, near theta (x*z) ∧ near theta (y*z) := by
  obtain ⟨S,subS,manyS,okS⟩ := hx
  obtain ⟨T,subT,manyT,okT⟩ := hy
  by_cases both : Disjoint S T
  · have bound := sum_le_sum_of_subset_of_nonneg (s := S ∪ T) (t := B)
      (union_subset subS subT) (f := w) (fun i hi _ => pos i hi)
    rw [sum_union both] at bound
    linarith
  obtain ⟨z,hz,hy⟩ := not_disjoint_iff.mp both
  exact ⟨z,subS hz,okS z hz,okT z hy⟩

lemma tau_value : tau = 1/16777216 := by norm_num [tau]

/-- At most half a turn apart, two points near the same angular center
must have actual difference at most twice the turns radius. -/
lemma near_difference {theta x y : ℝ} (hx : near theta x) (hy : near theta y)
    (small : |x-y| ≤ 1/2) : |x-y| ≤ 2*tau := by
  obtain ⟨n,hn⟩ := hx
  obtain ⟨m,hm⟩ := hy
  have hn' := abs_le.mp hn
  have hm' := abs_le.mp hm
  have hdist : |(x-y)-((n:ℝ)-(m:ℝ))| ≤ 2*tau := abs_le.mpr
    ⟨by linarith [hn'.1,hm'.2],by linarith [hn'.2,hm'.1]⟩
  have hs := abs_le.mp small
  have hd := abs_le.mp hdist
  have hnm : n = m := by
    by_contra h
    rcases lt_or_gt_of_ne h with h | h
    · have hi : n+1 ≤ m := by omega
      have hc : (n:ℝ)+1 ≤ (m:ℝ) := by exact_mod_cast hi
      rw [tau_value] at hd
      linarith [hs.1,hd.2]
    · have hi : m+1 ≤ n := by omega
      have hc : (m:ℝ)+1 ≤ (n:ℝ) := by exact_mod_cast hi
      rw [tau_value] at hd
      linarith [hs.2,hd.1]
  simpa [hnm] using hdist

/-- For a common point in an actual dyadic bucket, small frequency
difference implies the sharper lower-scale bound. -/
lemma bucket_gap {M x y z theta : ℝ} {k : ℕ} (hM : 0 < M)
    (lo : (2:ℝ)^k*M ≤ z) (hi : z < (2:ℝ)^(k+1)*M)
    (hx : near theta (x*z)) (hy : near theta (y*z))
    (small : |x-y| ≤ FrequencyPacking.length (1/M) (k+2)) :
    |x-y| ≤ FrequencyPacking.length (1/M) (k+23) := by
  have hz : 0 < z := lt_of_lt_of_le (by positivity) lo
  have hsmall : |x*z-y*z| ≤ 1/2 := by
    rw [← sub_mul,abs_mul,abs_of_pos hz]
    refine (mul_le_mul small hi.le hz.le (by unfold FrequencyPacking.length; positivity)).trans ?_
    rw [FrequencyPacking.length,pow_add,pow_succ (2:ℝ) k]
    field_simp
    norm_num
  have h := near_difference hx hy hsmall
  rw [← sub_mul,abs_mul,abs_of_pos hz,tau_value] at h
  have hlo := mul_le_mul_of_nonneg_left lo (abs_nonneg (x-y))
  calc
    _ ≤ (2*(1/16777216:ℝ))/((2:ℝ)^k*M) := (le_div_iff₀ (by positivity)).mpr (hlo.trans h)
    _ = _ := by rw [FrequencyPacking.length,pow_add]; field_simp; norm_num

end
end MultiplicationBudget.WidePhasePacking
