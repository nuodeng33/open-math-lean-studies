module

public import LogRank.NilWords
public import LogRank.NilMix

/-! Regroup the inner product by commutative exponents, without assuming that the coefficient array is symmetric. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.NilTest

open Finset
open scoped Classical
variable {Z : Type} {d k s j : ℕ}


open MvPolynomial
variable [DecidableEq Z]
open Jet Matrix
variable [Fintype Z] {u v f : Key Z d → ℝ}

theorem fiber_zero (m : Z →₀ ℕ) (hm : m ∈ (univ.image (expo (Z := Z) (d := d))))
    (hc : Square.central v) (hv : Bounded s v) (h : reduce s (ordinary f) = 0) :
    (∑ a : Key Z d, if m = expo a then f a * v a else 0) = 0 := by
  obtain ⟨w,_,rfl⟩ := mem_image.mp hm
  have he : (∑ a, if expo w = expo a then f a * v a else 0) =
      (ordinary f).coeff (expo w) * v w := by
    rw [ordinary_coeff,Finset.sum_mul]
    refine sum_congr rfl fun a _ => ?_
    by_cases ha : expo w = expo a
    · rw [ite_eq_left ha,ite_eq_left ha,hc w a (expo_perm ha)]
    rw [ite_eq_right ha,ite_eq_right ha,zero_mul]
  rw [he]
  by_cases hw : v w = 0
  · rw [hw,mul_zero]
  have ht (i : Z) : expo w i ≤ s := (expo_apply w i).trans_le (hv w hw i)
  rw [reduce_zero.mp h _ ht,zero_mul]

theorem dot_zero (hc : Square.central v) (hv : Bounded s v) (h : reduce s (ordinary f) = 0) :
    f ⬝ᵥ v = 0 := by
  let U := univ.image (expo (Z := Z) (d := d))
  calc
    _ = ∑ a, ∑ m ∈ U, if m = expo a then f a * v a else 0 := by
      apply sum_congr rfl
      intro a _
      have hu : expo a ∈ U := mem_image.mpr ⟨a,mem_univ _,rfl⟩
      simp [hu]
    _ = 0 := by rw [sum_comm]; exact sum_eq_zero fun m hm => fiber_zero m hm hc hv h

def detector (m : Z →₀ ℕ) (a : Key Z d) : ℝ := if m = expo a then 1 else 0

omit [Fintype Z] in
theorem detector_central (m : Z →₀ ℕ) : Square.central (detector (d := d) m) := by
  intro a c hp
  have he : expo a = expo c := congrArg Multiset.toFinsupp (Multiset.coe_eq_coe.mpr hp)
  rw [detector,he,detector]

omit [Fintype Z] in
theorem detector_bound {m : Z →₀ ℕ} (hm : ∀ i, m i ≤ s) :
    Bounded s (detector (d := d) m) := by
  intro a ha i
  have he : m = expo a := by_contra fun hh => ha (ite_eq_right hh)
  rw [← expo_apply,← he]
  exact hm i

theorem detector_dot (m : Z →₀ ℕ) (f : Key Z d → ℝ) :
    f ⬝ᵥ detector m = (ordinary f).coeff m := by
  rw [ordinary_coeff,dotProduct]
  apply sum_congr rfl
  intro a _
  rw [detector]
  split <;> simp

end LogRank.NilTest
