import KSFinalDyQuartet

namespace KSFinal
noncomputable section
namespace Dyadic
open Polynomial CycleRead

namespace Fermat


open Letter

theorem odd_expansion (a : ℕ) (v : ℤ) (hv : Odd v) :
    ∃ b : Bool, ∃ j : ℕ, j<2^a ∧ (2:ℤ)^(a+2)∣v-multiplier b*5^j := by
  induction a with
  | zero =>
    obtain ⟨k,hk⟩ := hv
    by_cases hh : k%2=0
    · refine ⟨false,0,by decide,?_⟩
      norm_num [multiplier]
      omega
    refine ⟨true,0,by decide,?_⟩
    norm_num [multiplier]
    omega
  | succ a ih =>
    obtain ⟨b,j,hj,w,hw⟩ := ih
    have h2 : (2:ℤ)^(a+1+2)=2^(a+2)*2 := by
      rw [show a+1+2=a+2+1 by omega,pow_succ]
    by_cases he : w%2=0
    · refine ⟨b,j,by rw [pow_succ];omega,w/2,?_⟩
      rw [hw,h2,mul_assoc]
      exact congrArg _ (by omega : w=2*(w/2))
    obtain ⟨s,hs⟩ := five_power a
    let u := multiplier b*5^j
    have hu := odd_unit b j
    obtain ⟨p,hp⟩ := hu.mul (show Odd (2*s+1) from ⟨s,rfl⟩)
    change u*(2*s+1)=2*p+1 at hp
    have hr : w-u*(2*s+1)=2*(w/2-p) := by omega
    refine ⟨b,j+2^a,by rw [pow_succ];omega,w/2-p,?_⟩
    rw [h2,mul_assoc,← hr,pow_add (5:ℤ),hs]
    unfold u
    rw [mul_sub,← hw]
    ring

theorem lower_entry {a : ℕ} {x : Letter} (h : live a x) :
    live (a+1) x ∧ entry (a+1) x=2*entry a x := by
  cases x with
  | half =>
    refine ⟨trivial,?_⟩
    rw [entry,entry,pow_succ (2:ℤ) (a+1),mul_comm]
  | node b e j =>
    obtain ⟨he,hj⟩ := h
    refine ⟨⟨by omega,hj⟩,?_⟩
    rw [entry,entry,show a+1-e=a-e+1 by omega,pow_succ]
    ring

theorem covers (a : ℕ) (v : ℤ) (hv : ¬(2:ℤ)^(a+2)∣v) :
    ∃ x : Letter, live a x ∧ (2:ℤ)^(a+2)∣v-entry a x := by
  induction a generalizing v with
  | zero =>
    norm_num at hv
    by_cases h1 : v%4=1
    · refine ⟨node false 0 0,⟨by decide,by decide⟩,?_⟩
      norm_num [entry,multiplier]
      omega
    by_cases h2 : v%4=2
    · refine ⟨half,trivial,?_⟩
      norm_num [entry]
      omega
    refine ⟨node true 0 0,⟨by decide,by decide⟩,?_⟩
    norm_num [entry,multiplier]
    omega
  | succ a ih =>
    have h2 : (2:ℤ)^(a+1+2)=2*2^(a+2) := by
      rw [show a+1+2=a+2+1 by omega,pow_succ,mul_comm]
    by_cases he : 2∣v
    · obtain ⟨z,rfl⟩ := he
      have hz : ¬(2:ℤ)^(a+2)∣z := fun ht => hv (by rw [h2];exact mul_dvd_mul (dvd_refl _) ht)
      obtain ⟨x,hx,ht⟩ := ih z hz
      obtain ⟨h,h'⟩ := lower_entry hx
      exact ⟨x,h,by rw [h2,h',← mul_sub];exact mul_dvd_mul (dvd_refl _) ht⟩
    have ho : Odd v := ⟨v/2,by omega⟩
    obtain ⟨b,j,hj,hh⟩ := odd_expansion (a+1) v ho
    exact ⟨node b (a+1) j,⟨le_rfl,hj⟩,by simpa [entry] using hh⟩

end Fermat

end Dyadic
end
end KSFinal
