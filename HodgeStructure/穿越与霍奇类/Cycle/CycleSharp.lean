import CycleGains
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! A single geometric progression detects each successive divisibility layer.
The union misses exactly the multiples of the final power, even for composite r. -/
open Finset
noncomputable section
namespace SpectralMenu.Renewal

variable {r j : ℕ}

private theorem geometric_zero (hr : 2 ≤ r) (w : ℂ) :
    (∑ i ∈ range r, w^i) = 0 ↔ w^r = 1 ∧ w ≠ 1 := by
  have he := geom_sum_mul w r
  constructor
  · intro h
    refine ⟨sub_eq_zero.mp ?_,?_⟩
    · rw [← he,h,zero_mul]
    · intro hw
      have hr' : r ≠ 0 := by omega
      simp [hw, hr'] at h
  · rintro ⟨h,hn⟩
    exact (mul_eq_zero.mp (he.trans (sub_eq_zero.mpr h))).resolve_right (sub_ne_zero.mpr hn)

/-- Layer k consists of the multiples of r^k that are not multiples of r^(k+1).
One spectrum and one fixed profile work simultaneously for all indices. -/
theorem sharp_layer (hr : 2 ≤ r) (k : ℕ) :
    ∃ F : Modes r, ∃ x : Profile r, ∀ n : ℕ,
      Ends F x (r-2) n ↔ r^k ∣ n+1 ∧ ¬ r^(k+1) ∣ n+1 := by
  let d := r^(k+1)
  have hd : r ≤ d := Nat.le_self_pow (Nat.succ_ne_zero k) r
  have hd' : d ≠ 0 := by omega
  let z := Complex.exp (2*Real.pi*Complex.I/d)
  have hz : IsPrimitiveRoot z d := Complex.isPrimitiveRoot_exp _ hd'
  let F : Modes r := ⟨fun i => z^i.val,fun i => pow_ne_zero _ (hz.ne_zero hd'),
    fun i l he => Fin.ext (hz.pow_inj (i.isLt.trans_le hd) (l.isLt.trans_le hd) he)⟩
  let x : Profile r := ⟨fun i => ((F.a i)^(r-2))⁻¹,by
    intro i hi
    change ((z^i.val)^(r-2))⁻¹ = 1
    rw [hi,pow_zero,one_pow,inv_one]⟩
  refine ⟨F,x,fun n => ?_⟩
  have he : Ends F x (r-2) n ↔ read F x (n+(r-1)) = 0 := by
    refine ⟨fun h => h _ (by omega) (by omega),?_⟩
    intro h i hi hl
    rw [show i = r-1 by omega]
    exact h
  have hs : read F x (n+(r-1)) = ∑ i ∈ range r, (z^(n+1))^i := by
    rw [read,← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    change ((F.a i)^(r-2))⁻¹ * (F.a i)^(n+(r-1)) = (z^(n+1))^i.val
    rw [show n+(r-1) = (r-2)+(n+1) by omega,pow_add,
      inv_mul_cancel_left₀ (pow_ne_zero _ (F.nz i))]
    change (z^i.val)^(n+1) = (z^(n+1))^i.val
    rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  have hdvd : d ∣ (n+1)*r ↔ r^k ∣ n+1 := by
    rw [show d = r^k*r from pow_succ _ _,mul_dvd_mul_iff_right (show r ≠ 0 by omega)]
  rw [he,hs,geometric_zero hr,← pow_mul,hz.pow_eq_one_iff_dvd,
    ne_eq,hz.pow_eq_one_iff_dvd,hdvd]

/-- One fixed menu answers the first r^j - 1 indices and fails at the next.
The same exact criterion holds thereafter, with period r^j. -/
theorem sharp_modes (hr : 2 ≤ r) (hj : 0 < j) :
    ∃ F : Fin j → Modes r, ∃ x : Fin j → Profile r, ∀ n : ℕ,
      (∃ i, Ends (F i) (x i) (r-2) n) ↔ ¬ r^j ∣ n+1 := by
  choose F x hx using fun i : Fin j => sharp_layer hr i.val
  refine ⟨F,x,fun n => ?_⟩
  constructor
  · rintro ⟨i,hi⟩ h
    exact ((hx i n).mp hi).2 ((pow_dvd_pow r i.isLt).trans h)
  · intro h
    have last : ¬ r^(j-1+1) ∣ n+1 := by rwa [Nat.sub_add_cancel hj]
    have ex : ∃ k : ℕ, ¬ r^(k+1) ∣ n+1 := ⟨j-1,last⟩
    have hk : Nat.find ex ≤ j-1 := Nat.find_min' ex last
    let i : Fin j := ⟨Nat.find ex, by omega⟩
    refine ⟨i,(hx i n).mpr ⟨?_,Nat.find_spec ex⟩⟩
    change r^(Nat.find ex) ∣ n+1
    by_cases h0 : Nat.find ex = 0
    · rw [h0,pow_zero]
      exact one_dvd _
    have hp := not_not.mp (Nat.find_min ex (show Nat.find ex - 1 < Nat.find ex by omega))
    rwa [Nat.sub_add_cancel (show 1 ≤ Nat.find ex by omega)] at hp

end SpectralMenu.Renewal
end
