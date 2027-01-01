import LPEnvelope
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace LastPlateau

def mass (a : ℕ → ℕ) (n : ℕ) : ℝ := ∑ i ∈ Finset.range n, (a i : ℝ)
def moment (a : ℕ → ℕ) (n : ℕ) : ℝ := ∑ i ∈ Finset.range n, (i : ℝ)*a i

theorem mass_next (a : ℕ → ℕ) (n : ℕ) :
    mass a (n+1) = mass a n + a n := by
  simp only [mass,Finset.sum_range_succ]

theorem moment_next (a : ℕ → ℕ) (n : ℕ) :
    moment a (n+1) = moment a n + n*(a n : ℝ) := by
  simp only [moment,Finset.sum_range_succ]

theorem split (a : ℕ → ℕ) (n z : ℕ) :
    mass a (n+z) = mass a n + mass (fun i ↦ a (n+i)) z ∧
    moment a (n+z) = moment a n + (n : ℝ)*mass (fun i ↦ a (n+i)) z +
                        moment (fun i ↦ a (n+i)) z := by
  induction z with
  | zero => simp [mass,moment]
  | succ z ih =>
    rw [← Nat.add_assoc,mass_next,moment_next,ih.1,ih.2,mass_next,moment_next]
    push_cast
    constructor <;> ring

theorem fall (b : ℕ → ℕ) (z : ℕ) (h : ∀ i < z, b (i+1) < b i) :
    z + b z ≤ b 0 ∧
    2*(z : ℝ)*b z + z*(z+1 : ℝ) ≤ 2*mass b z ∧
    (z : ℝ) ≤ mass b z ∧
    12*(moment b z + mass b z) ≤ (6*(z : ℝ)+6)*mass b z - (z:ℝ)^3 + z := by
  induction z with
  | zero => simp [mass,moment]
  | succ z ih =>
    obtain ⟨hu,hc,hz,ht⟩ := ih (fun i hi ↦ h i (by omega))
    have hx := h z (by omega)
    have hy : (b (z+1) : ℝ) + 1 ≤ b z := by exact_mod_cast hx
    have hz' : 0 ≤ (z : ℝ) := Nat.cast_nonneg _
    have ht' : 0 ≤ (b (z+1) : ℝ) := Nat.cast_nonneg _
    rw [mass_next,moment_next]
    push_cast
    refine ⟨by omega,?_,?_,?_⟩
    · linarith only [hc,mul_le_mul_of_nonneg_left hy (show 0 ≤ (z:ℝ)+1 by linarith)]
    · linarith only [hy,hz,ht']
    · linarith only [hc,ht]

theorem ramp (a : ℕ → ℕ) (m : ℕ) (h : ∀ i < m, i+1 ≤ a i) :
    (m : ℝ) ≤ mass a m ∧
    (m : ℝ)*(m+1) ≤ 2*mass a m ∧
    (m : ℝ)*(m+1)*(m-1) ≤ 6*((m-1 : ℝ)*mass a m-moment a m) := by
  induction m with
  | zero => simp [mass,moment]
  | succ m ih =>
    obtain ⟨hd,hc,ht⟩ := ih (fun i hi ↦ h i (by omega))
    have hm : (m : ℝ)+1 ≤ a m := by exact_mod_cast h m (by omega)
    have hm' : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
    rw [mass_next,moment_next]
    push_cast
    refine ⟨?_,?_,?_⟩
    · linarith only [hm,hd,hm']
    · linarith only [hm,hc]
    · linarith only [hc,ht]

theorem front (a : ℕ → ℕ) (s n : ℕ) (hn : s ≤ n)
    (h : ∀ i < n, min (i+1) s ≤ a i) :
    2*(s : ℝ)*n - s*(s-1 : ℝ) ≤ 2*mass a n ∧
    3*(s : ℝ)*(n-1)*(n-1-s+2)+s*(s-1:ℝ)*(s-2) ≤
        6*((n-1 : ℝ)*mass a n-moment a n) := by
  induction n, hn using Nat.le_induction with
  | base =>
    obtain ⟨-,hc,ht⟩ := ramp a s fun i hi ↦ by
      have := h i hi
      omega
    constructor
    · linarith only [hc]
    · linarith only [ht]
  | succ n hn ih =>
    obtain ⟨hc,ht⟩ := ih (fun i hi ↦ h i (by omega))
    have he : s ≤ a n := by have := h n (by omega); omega
    have hm : (s : ℝ) ≤ a n := by exact_mod_cast he
    rw [mass_next,moment_next]
    push_cast
    constructor
    · linarith only [hc,hm]
    · linarith only [hc,ht]

end LastPlateau