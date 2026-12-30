import KSFinalCcStep

namespace KSFinal
noncomputable section
namespace CellCost
open Dyadic.Fermat Dyadic.Fermat.Letter

variable {a : ℕ}

def width (S : Word) (e : ℕ) : ℤ := ∑ j∈Finset.range (2^e), |measure e j S|
def edge (S : Word) (e : ℕ) : ℤ := ∑ j∈Finset.range (2^e), |diff S e j|
def start (S : Word) (e : ℕ) : ℤ := ∑ j∈Finset.range (2^e), birth S e j

theorem last_width {S : Word} (h : Makes a S) : width S a=0 := by
  apply Finset.sum_eq_zero
  intro j hj
  rw [leaf h (Finset.mem_range.mp hj),abs_zero]

theorem predecessor (S : Word) (e : ℕ) :
    ∑ j∈Finset.range (2^(e+1)), |prior S (e+1) j|=2*width S e := by
  rw [pow_succ,Nat.mul_two,Finset.sum_range_add,width,two_mul]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro j hj <;>
    simp [prior,Nat.mod_eq_of_lt (Finset.mem_range.mp hj)]

theorem start_eq (S : Word) (e : ℕ) :
    start S e=width S e+edge S e-∑ j∈Finset.range (2^e), |prior S e j| := by
  simp only [start,birth,Finset.sum_sub_distrib,Finset.sum_add_distrib,width,edge]

theorem start_nonneg (S : Word) (e : ℕ) : 0≤start S e :=
  Finset.sum_nonneg fun j hj => (growth S e j (Finset.mem_range.mp hj)).1

theorem start_each (S : Word) (e j : ℕ) (hj : j<2^e) : birth S e j≤start S e :=
  Finset.single_le_sum (f:=fun i => birth S e i)
    (fun i hi => (growth S e i (Finset.mem_range.mp hi)).1) (Finset.mem_range.mpr hj)

def cost (a : ℕ) (S : Word) := ∑ e∈Finset.range a, width S e
def due (a : ℕ) (S : Word) := ∑ e∈Finset.range (a+1), edge S e
def reserve (a : ℕ) (S : Word) := ∑ e∈Finset.range (a+1), start S e

theorem telescope (a : ℕ) (S : Word) :
    due a S + width S a=cost a S + reserve a S := by
  induction a with
  | zero => simp [cost,due,reserve,start_eq,prior,add_comm]
  | succ a ih =>
    rw [due,Finset.sum_range_succ,cost,Finset.sum_range_succ (width S),
      reserve,Finset.sum_range_succ (start S),start_eq S (a+1),predecessor]
    unfold due reserve cost at ih
    linarith

end CellCost
end
end KSFinal
