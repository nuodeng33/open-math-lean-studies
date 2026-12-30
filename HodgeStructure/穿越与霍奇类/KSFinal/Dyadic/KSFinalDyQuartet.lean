import KSFinalDyShift
import Mathlib.Tactic.Linarith

namespace KSFinal
noncomputable section
namespace Dyadic
open Polynomial CycleRead

namespace Fermat


open Letter

theorem rem {x y H : ℤ} (p : ℤ) (h : x=y+2*H*p)
    (h0 : 0≤y) (h1 : y<2*H) : x%(2*H)=y := by
  rw [h,Int.add_mul_emod_self_left,Int.emod_eq_of_lt h0 h1]

theorem half_sum (H x w v : ℤ) (hh : 0<H) (hx : ¬H∣x) (hw : Odd w) (hv : Odd v) :
    x%(2*H)+(x+H*w)%(2*H)+ (H*v)%(2*H)+(-(2*x))%(2*H)=4*H := by
  obtain ⟨s,rfl⟩ := hw
  obtain ⟨t,rfl⟩ := hv
  let r := x%H
  let d := x/H
  have he : x=r+H*d := (Int.emod_add_mul_ediv _ _).symm
  have hr : 0<r := lt_of_le_of_ne (Int.emod_nonneg x hh.ne')
    (Ne.symm fun hz => hx (Int.dvd_iff_emod_eq_zero.mpr hz))
  have hl : r<H := Int.emod_lt_of_pos x hh
  have h0 : (H*(2*t+1))%(2*H)=H := rem t (by ring) hh.le (by omega)
  have h1 : (-(2*x))%(2*H)=2*H-2*r :=
    rem (-(d+1)) (by rw [he];ring) (by omega) (by omega)
  rw [h0,h1]
  by_cases hp : d%2=0
  · have hd : d=2*(d/2) := by omega
    have ha : x%(2*H)=r := rem (d/2) (by rw [he];nth_rw 1 [hd];ring) hr.le (by omega)
    have hb : (x+H*(2*s+1))%(2*H)=r+H :=
      rem (d/2+s) (by rw [he];nth_rw 1 [hd];ring) (by omega) (by omega)
    omega
  have hd : d=2*(d/2)+1 := by omega
  have ha : x%(2*H)=r+H := rem (d/2) (by rw [he];nth_rw 1 [hd];ring) (by omega) (by omega)
  have hb : (x+H*(2*s+1))%(2*H)=r :=
    rem (d/2+s+1) (by rw [he];nth_rw 1 [hd];ring) hr.le (by omega)
  omega

def residues (a : ℕ) (v : ℤ) (S : Word) : ℤ :=
  (S.map fun x => (v*entry a x)%(2^(a+2))).sum

/-- Every odd coefficient conjugate of a four-letter block
    has residue sum twice the covering degree. -/
theorem quartet {a e : ℕ} (he : e<a) (b : Bool) (j : ℕ) (v : ℤ) (hv : Odd v) :
    residues a v (cell b e j)=2*2^(a+2) := by
  let x := entry a (node b (e+1) j)
  obtain ⟨w,hw,ht⟩ := twin_entry he b j
  have hm : (2:ℤ)^(a+2)=2*2^(a+1) := by rw [pow_succ (2:ℤ) (a+1),mul_comm]
  have hx : ¬(2:ℤ)^(a+1)∣v*x := by
    rw [show v*x=2^(a-(e+1))*(v*(multiplier b*5^j)) by unfold x entry;ring]
    exact two_order (by omega) (hv.mul (odd_unit b j))
  have hh := half_sum ((2:ℤ)^(a+1)) (v*x) (v*w) v (by positivity) hx (hv.mul hw) hv
  simp only [residues,cell,split,atom,Multiset.map_add,Multiset.sum_add,
    Multiset.map_singleton,Multiset.sum_singleton,ht,parent_entry he,hm]
  rw [show entry a half=2^(a+1) from rfl,show v*(entry a (node b (e+1) j)+2^(a+1)*w)=
      v*x+2^(a+1)*(v*w) by unfold x;ring,
    show v*(-(2*entry a (node b (e+1) j)))= -(2*(v*x)) by unfold x;ring,
    mul_comm v ((2:ℤ)^(a+1))]
  change (v*x)%(2*2^(a+1)) + _ + _ + _ = _
  linarith

end Fermat

end Dyadic
end
end KSFinal
