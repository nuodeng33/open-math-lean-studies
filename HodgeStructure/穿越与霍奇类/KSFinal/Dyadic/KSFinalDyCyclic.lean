import KSFinalDyInject

namespace KSFinal
noncomputable section
namespace Dyadic
open Polynomial CycleRead

namespace Weight


def shift : Module.End ℚ (ℕ→ℚ) where
  toFun x i := x (i+1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem shift_at (x : ℕ→ℚ) (n i : ℕ) : (shift^n) x i=x (i+n) := by
  induction n generalizing i with
  | zero => rw [pow_zero,one_apply_eq_self,Nat.add_zero]
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp]
    change (shift^n) x (i+1)=_
    rw [ih,show i+1+n=i+(n+1) by omega]

theorem repeated (a j k : ℕ) : w a (j+2^a*k)=w a j := by
  have hh (r : ℕ) : w a (r+2^a)=w a r := by
    obtain ⟨s,hs⟩ := Fermat.five_power a
    have he : (5:ℤ)^(r+2^a) = 5^r+2^(a+2)*(5^r*(2*s+1)) := by rw [pow_add,hs];ring
    rw [w,w,he,Int.add_mul_emod_self_left]
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ,← add_assoc,hh,ih]

theorem sum_periodic (g : ℕ→ℚ) (h : ℕ) (hg : ∀ i, g (i+h)=g i) (k : ℕ) :
    ∑ i∈Finset.range h, g (k+i)=∑ i∈Finset.range h, g i := by
  apply add_left_cancel (a:=∑ i∈Finset.range k,g i)
  rw [← Finset.sum_range_add,add_comm k h,Finset.sum_range_add,add_comm]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [add_comm h i,hg]

def read (a : ℕ) (z : ℕ→ℚ) (v : ℕ) :=
  ∑ j∈Finset.range (2^a), w a (j+v) * z j

/-- All actual unit shifts of the dyadic signature distinguish
    every rational coefficient column of length 2^a. -/
theorem detect (a : ℕ) (z : ℕ→ℚ) (hz : ∀ v, read a z v=0) :
    ∀ j<2^a, z j=0 := by
  let h := 2^a
  let x := fun t => z (t%h)
  have hx : (shift^h) x=x := by
    funext i
    rw [shift_at]
    simp [x]
  have hs : total shift a x=0 := by
    funext t
    rw [total_val,Finset.sum_apply]
    let v := h*(t+1)-t
    have hp : 0<h := by unfold h;positivity
    have hv : t+v=h*(t+1) := by
      have hh : t+1≤h*(t+1) := Nat.le_mul_of_pos_left _ hp
      unfold v
      omega
    let g := fun j => w a (j+v)*x j
    have hg (i) : g (i+h)=g i := by
      have hw : w a (i+h+v)=w a (i+v) := by
        rw [show i+h+v=i+v+2^a*1 by unfold h;omega,repeated]
      simp only [g,hw,x,Nat.add_mod_right]
    change _= (0:ℚ)
    rw [← hz v]
    calc
      _ = ∑ i∈Finset.range h, g (t+i) := by
        apply Finset.sum_congr rfl
        intro i _
        have he : t+i+v=i+2^a*(t+1) := by rw [show 2^a=h from rfl,← hv];omega
        simp only [Pi.smul_apply,shift_at,smul_eq_mul,g,he,repeated]
      _ = _ := by
        rw [sum_periodic g h hg t,read]
        apply Finset.sum_congr rfl
        intro j hj
        have hj' : j<h := Finset.mem_range.mp hj
        simp only [g,x,Nat.mod_eq_of_lt hj']
  have he := faithful shift a x hx hs
  intro j hj
  have hj' : j<h := hj
  simpa [x,Nat.mod_eq_of_lt hj'] using congrFun he j

end Weight

end Dyadic
end
end KSFinal
