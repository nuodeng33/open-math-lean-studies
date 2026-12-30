import KSFinalDySelf

namespace KSFinal
noncomputable section
namespace Dyadic
open Polynomial CycleRead

namespace Fermat


open Letter
variable {a e : ℕ}

theorem five_power (e : ℕ) :
    ∃ w : ℤ, (5:ℤ)^(2^e)=1+2^(e+2)*(2*w+1) := by
  induction e with
  | zero => exact ⟨0,by norm_num⟩
  | succ e ih =>
    obtain ⟨w,hw⟩ := ih
    refine ⟨w+2^e*(2*w+1)^2,?_⟩
    rw [pow_succ (2:ℕ),pow_mul,hw,show e+1+2=e+3 by omega,
      pow_add (2:ℤ) e 3,pow_add (2:ℤ) e 2]
    ring

theorem odd_unit (b : Bool) (j : ℕ) : Odd (multiplier b*5^j) := by
  have hu : Odd (multiplier b) := by
    cases b
    · exact ⟨0,by norm_num [multiplier]⟩
    exact ⟨-1,by norm_num [multiplier]⟩
  exact hu.mul ((show Odd (5:ℤ) from ⟨2,rfl⟩).pow)

theorem two_order {p q : ℕ} (h : p<q) {v : ℤ} (hv : Odd v) :
    ¬(2:ℤ)^q ∣ 2^p*v := by
  intro he
  have hh := (pow_dvd_pow (2:ℤ) h).trans he
  rw [pow_succ,mul_dvd_mul_iff_left (pow_ne_zero p (by decide : (2:ℤ)≠0))] at hh
  obtain ⟨s,hs⟩ := hv
  omega

theorem entry_not_zero (v : ℤ) (hv : Odd v) (x : Letter) :
    ¬(2:ℤ)^(a+2) ∣ v*entry a x := by
  cases x with
  | half =>
    rw [entry,mul_comm]
    exact two_order (by omega) hv
  | node b e j =>
    rw [entry,show v*(multiplier b*2^(a-e)*5^j) =
      2^(a-e)*(v*(multiplier b*5^j)) by ring]
    exact two_order (by omega) (hv.mul (odd_unit b j))

theorem parent_entry (h : e<a) (b : Bool) (j : ℕ) :
    entry a (node (!b) e j) = -(2*entry a (node b (e+1) j)) := by
  have hs : multiplier (!b) = -multiplier b := by cases b <;> norm_num [multiplier]
  rw [entry,entry,hs,show a-e=a-(e+1)+1 by omega,pow_succ]
  ring

theorem twin_entry (h : e<a) (b : Bool) (j : ℕ) :
    ∃ w : ℤ, Odd w ∧ entry a (node b (e+1) (j+2^e)) =
      entry a (node b (e+1) j)+2^(a+1)*w := by
  obtain ⟨s,hs⟩ := five_power e
  refine ⟨multiplier b*5^j*(2*s+1),(odd_unit b j).mul ⟨s,rfl⟩,?_⟩
  have he : (2:ℤ)^(a+1)=2^(a-(e+1))*2^(e+2) := by
    rw [← pow_add,show a-(e+1)+(e+2)=a+1 by omega]
  rw [entry,entry,pow_add (5:ℤ),hs,he]
  ring

end Fermat

end Dyadic
end
end KSFinal
