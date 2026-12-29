module

public import LogRank.PeriodObservation

/-! Polynomial bookkeeping over positive bit-lengths with effective constants. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Periods

open Finset Matrix Compression Moment
open scoped Classical
variable {X Y : Type} {n k p q t : ℕ}


def Grows (f : ℕ → ℕ) : Prop := ∃ A p : ℕ, ∀ x : ℕ, 1 ≤ x → f x ≤ A * x^p

variable {u v : ℕ → ℕ}

theorem input : Grows (fun x => x) := ⟨1,1,fun x _ => by simp⟩

theorem fixed (a : ℕ) : Grows (fun _ => a) := ⟨a,0,fun x _ => by simp⟩

theorem Grows.add (hu : Grows u) (hv : Grows v) : Grows (fun x => u x + v x) := by
  obtain ⟨A,p,ha⟩ := hu
  obtain ⟨B,q,hb⟩ := hv
  refine ⟨A+B,max p q,fun x hx => ?_⟩
  rw [add_mul]
  exact Nat.add_le_add
    ((ha x hx).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hx (le_max_left _ _))))
    ((hb x hx).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hx (le_max_right _ _))))

theorem Grows.mul (hu : Grows u) (hv : Grows v) : Grows (fun x => u x * v x) := by
  obtain ⟨A,p,ha⟩ := hu
  obtain ⟨B,q,hb⟩ := hv
  refine ⟨A*B,p+q,fun x hx => ?_⟩
  rw [pow_add,mul_mul_mul_comm A B]
  exact Nat.mul_le_mul (ha x hx) (hb x hx)

theorem Grows.pow (hu : Grows u) (n : ℕ) : Grows (fun x => (u x)^n) := by
  obtain ⟨A,p,ha⟩ := hu
  exact ⟨A^n,p*n,fun x hx => (Nat.pow_le_pow_left (ha x hx) n).trans_eq
    (by rw [mul_pow,pow_mul])⟩

theorem grows_block (hu : Grows u) (hv : Grows v) :
    Grows (fun x => blockBits (u x) (v x)) := by
  have hp : Grows (fun x => power (v x)) := ((fixed 6).add hv).add hv
  have hl : Grows (fun x => loss (u x) (v x)) := ((fixed 32).mul hu).mul hp
  have hf : Grows (fun x => fuel (u x) (v x)) := ((fixed 16).mul hu).mul (hl.add (fixed 1))
  have hn : Grows (fun x => need (u x) (v x) (fuel (u x) (v x))) :=
    ((fixed 12).add (hf.add hl)).add (hu.mul hp)
  have hs := ((fixed 8192).mul (((fixed 2).mul hn).pow 2)).pow 2
  have hi : Grows (fun x => indexBits (u x) (v x)) :=
    (fixed 2).mul ((fixed 1).add (hf.mul hs))
  exact (hf.mul (hl.add hi)).add (fixed 2)

def total (k : ℕ) := denseCost (k+1) k (menuCost (k+1) k)

theorem grows_total (hu : Grows u) : Grows (fun x => total (u x)) := by
  have hm := hu.add (fixed 1)
  have hc : Grows (fun x => menuCost (u x+1) (u x)) :=
    ((hu.add (fixed 2)).mul (((fixed 2).mul hm).add (fixed 2))).add (fixed 2)
  have hh := hc.add (hm.mul (hc.add hc))
  have hh' := hh.add hh
  have hb := (grows_block (hm.add (fixed 1)) hh').add hm
  exact (((fixed 2).mul hu).add hm).add (hb.add (hb.add hh'))

end LogRank.Periods
