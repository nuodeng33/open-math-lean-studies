import RealTests
import DynamicTree
open Finset Filter OrderWindow
open scoped Topology Classical
noncomputable section
namespace ScalarDecision

variable {s n : ℕ} {T : Finset ℕ}

open BoundaryGram

/-- Linear system accessible from just 2*s terms. Indices start at zero,
so y 0 is the moment of order one. The system need not be invertible. -/
def Fits (s : ℕ) (y : Stream) (a : ℕ → ℝ) : Prop :=
  ∀ k < s, y (k+s) = ∑ i ∈ range s, a i * y (k+i)

def Recurs (s : ℕ) (y : Stream) (a : ℕ → ℝ) : Prop :=
  ∀ k, y (k+s) = ∑ i ∈ range s, a i * y (k+i)

theorem initial_alt (n : ℕ) : Alternates (range n) := by
  intro i _ j hj h hn
  have hu : j ≤ i+1 := by
    by_contra! hl
    exact hn (i+1) (mem_range.mpr (hl.trans (mem_range.mp hj))) (by omega) hl
  omega

theorem make_rule (v : Signal s) :
    ∃ a : ℕ → ℝ, ∀ x ∈ v.sites, x^s = ∑ i ∈ range s, a i * x^i := by
  have hc := card_range v.sites.card
  have ht := alternating_separates v.nz (initial_alt v.sites.card) hc.le
  obtain ⟨a,ha⟩ := interpolate_set hc ht (fun x => x^s)
  refine ⟨fun i => if i < v.sites.card then a i else 0,?_⟩
  intro x hx
  rw [← ha x hx]
  calc
    _ = ∑ i ∈ range v.sites.card, (if i < v.sites.card then a i else 0) * x^i :=
      sum_congr rfl fun i hi => by rw [ite_eq_left (mem_range.mp hi)]
    _ = _ := sum_subset (range_mono v.size) fun i _ hi => by
      rw [ite_eq_right (fun h => hi (mem_range.mpr h)), zero_mul]

def residue (s : ℕ) (a : ℕ → ℝ) (x : ℝ) := x^s - ∑ i ∈ range s, a i * x^i

theorem residual (v : Signal s) (y : Stream) (hy : ∀ k, y k = v.value (k+1)) (a : ℕ → ℝ)
    (k : ℕ) : y (k+s) - (∑ i ∈ range s, a i * y (k+i)) =
      ∑ x ∈ v.sites, (v.mass x * residue s a x) * x^(1+k) := by
  simp only [hy,Signal.value, mul_sum]
  rw [sum_comm (s := range s),← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [residue,mul_sub,sub_mul,pow_add,pow_add]
  simp only [mul_sum,sum_mul,pow_add]
  congr 1
  · ring
  exact sum_congr rfl fun _ _ => by ring

theorem hankel_exists (v : Signal s) (y : Stream) (hy : ∀ k, y k = v.value (k+1)) :
    ∃ a, Fits s y a := by
  obtain ⟨a,ha⟩ := make_rule v
  refine ⟨a,fun k _ => sub_eq_zero.mp ?_⟩
  rw [residual v y hy a k]
  exact sum_eq_zero fun x hx => by rw [residue,← ha x hx,sub_self,mul_zero,zero_mul]

/-- Every solution works, even for invisible sites and singular Hankel tables. -/
theorem hankel_any (v : Signal s) (y : Stream) (hy : ∀ k, y k = v.value (k+1))
    (a : ℕ → ℝ) (h : Fits s y a) : Recurs s y a := by
  have hz (k : ℕ) (hk : k < v.sites.card) :
      (∑ x ∈ v.sites, (v.mass x * residue s a x) * x^(1+k)) = 0 :=
    (residual v y hy a k).symm.trans (sub_eq_zero.mpr (h k (hk.trans_le v.size)))
  intro k
  rw [← sub_eq_zero,residual v y hy a k]
  exact OrderWindow.backward _ v.nz _ 1 hz _

end ScalarDecision
end
