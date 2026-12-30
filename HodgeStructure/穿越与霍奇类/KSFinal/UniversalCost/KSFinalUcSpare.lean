import KSFinalRnCritical

namespace KSFinal
noncomputable section
namespace UniversalCost
open Rounding SurfaceBridge Helly Surface CellCost Dyadic.Fermat Dyadic.Fermat.Letter

open scoped Classical
variable {a r N : ℕ} {W : Tag r→Word}

/-- A spare position at the deepest internal level, outside the path
    used to detect the minimal conflict. -/
def extra (r : ℕ) : Key (r+2) :=
  ⟨⟨r+1,by omega⟩,⟨1,one_lt_pow₀ (n:=r+1) (by decide) (by omega)⟩⟩

def anchor (r : ℕ) := gate (extra r) true

theorem extra_index (r : ℕ) : pathIndex (extra r)=2*r+2 := by
  change (if (1:ℕ)%2=0 then r+1-(r+1) else r+1+(r+1))=2*r+2
  norm_num
  omega

theorem anchor_size (r : ℕ) : (anchor r).card=4 := by
  simp [anchor,gate_eq,fork_size,atom]

theorem anchor_build (r : ℕ) : Build (r+2) (anchor r) 1 := simple _ _

def extend (j : Tag r) : Value (r+2) := fun i => if i=extra r then -1 else shade j i

theorem shade_zero_one (j : Tag r) (i : Key (r+2)) : shade j i=0 ∨ shade j i=1 := by
  unfold shade stepMask
  split <;> simp

theorem valid (j : Tag r) : Test (extend j) := by
  constructor
  · intro i
    by_cases h : i=extra r
    · simp [extend,h]
    rw [extend,ite_eq_right h]
    exact (shade_valid j).1 i
  intro i k h
  by_cases hi : i=extra r
  · have hk : k≠extra r := fun e => h.ne (hi.trans e.symm)
    rw [extend,extend,ite_eq_right hk,ite_eq_left hi]
    rcases shade_zero_one j k with hh|hh <;> rw [hh] <;> norm_num
  by_cases hk : k=extra r
  · rw [extend,extend,ite_eq_right hi,ite_eq_left hk]
    rcases shade_zero_one j i with hh|hh <;> rw [hh] <;> norm_num
  rw [extend,extend,ite_eq_right hi,ite_eq_right hk]
  exact (shade_valid j).2 i k h

theorem anchor_pay (j : Tag r) : payoff (extend j) (anchor r)=1 := by
  rw [payoff_eq,anchor,unit_read,unit_score,extend,ite_eq_left rfl]
  exact color_square true

end UniversalCost
end
end KSFinal
