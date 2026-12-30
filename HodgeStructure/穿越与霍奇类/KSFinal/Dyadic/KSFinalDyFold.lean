import KSFinalDyAnti

namespace KSFinal
noncomputable section
namespace Dyadic
open Polynomial CycleRead

namespace Weight


def w (a j : ℕ) : ℚ :=
  ((2^(a+1) - ((5:ℤ)^j % 2^(a+2)) : ℤ):ℚ)

theorem carry (H x u : ℤ) (hh : 0<H) (hu : Odd u) :
    x%(2*H)+(x+H*u)%(2*H)=2*(x%H)+H ∧ x%(2*H)≠(x+H*u)%(2*H) := by
  obtain ⟨s,rfl⟩ := hu
  let r := x%H
  let d := x/H
  have he : x=r+H*d := (Int.emod_add_mul_ediv _ _).symm
  have hr : 0≤r := Int.emod_nonneg x hh.ne'
  have hl : r<H := Int.emod_lt_of_pos x hh
  by_cases hp : d%2=0
  · have hd : d=2*(d/2) := by omega
    have ha : x%(2*H)=r := Fermat.rem (d/2) (by rw [he];nth_rw 1 [hd];ring) hr (by omega)
    have hb : (x+H*(2*s+1))%(2*H)=r+H :=
      Fermat.rem (d/2+s) (by rw [he];nth_rw 1 [hd];ring) (by omega) (by omega)
    omega
  have hd : d=2*(d/2)+1 := by omega
  have ha : x%(2*H)=r+H := Fermat.rem (d/2) (by rw [he];nth_rw 1 [hd];ring)
    (by omega) (by omega)
  have hb : (x+H*(2*s+1))%(2*H)=r :=
    Fermat.rem (d/2+s+1) (by rw [he];nth_rw 1 [hd];ring) hr (by omega)
  omega

theorem fold (a j : ℕ) :
    w (a+1) j+w (a+1) (2^a+j)=2*w a j ∧
      w (a+1) j ≠ w (a+1) (2^a+j) := by
  obtain ⟨s,hs⟩ := Fermat.five_power a
  let u := (2*s+1)*(5:ℤ)^j
  have hu : Odd u := (show Odd (2*s+1) from ⟨s,rfl⟩).mul ((show Odd (5:ℤ) from ⟨2,rfl⟩).pow)
  have hw : (5:ℤ)^(2^a+j)=5^j+2^(a+2)*u := by rw [pow_add,hs]; unfold u;ring
  have hm : (2:ℤ)^(a+1+2)=2*2^(a+2) := by
    rw [show a+1+2=a+2+1 by omega,pow_succ,mul_comm]
  obtain ⟨h,h'⟩ := carry ((2:ℤ)^(a+2)) ((5:ℤ)^j) u (by positivity) hu
  have hv : (2:ℤ)^(a+2)=2*2^(a+1) := by
    rw [pow_succ (2:ℤ) (a+1),mul_comm]
  unfold w
  rw [hw,hm]
  constructor
  · exact_mod_cast (show
      (2^(a+1+1) - ((5:ℤ)^j % (2*2^(a+2)))) +
      (2^(a+1+1) - ((5^j+2^(a+2)*u) % (2*2^(a+2)))) =
       2*(2^(a+1)-((5:ℤ)^j % (2^(a+2)))) by omega)
  intro he
  have he' := Int.cast_injective (α:=ℚ) he
  omega

end Weight

end Dyadic
end
end KSFinal
