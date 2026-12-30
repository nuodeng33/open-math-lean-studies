import KSFinalCcPacket
import Mathlib.Data.Multiset.Filter

namespace KSFinal
noncomputable section
namespace CellCost
open Dyadic.Fermat Dyadic.Fermat.Letter

variable {a : ℕ}

open scoped Classical

/-- Discard malformed auxiliary letters on both sides. The input itself
    is never altered when it is a live word. -/
def trim (a : ℕ) (S : Word) : Word := by
  classical
  exact S.filter (live a)

variable {S T : Word}

theorem trim_fixed (h : ∀ x∈S, live a x) : trim a S=S := by
  unfold trim
  exact Multiset.filter_eq_self.mpr h

theorem trim_add (a : ℕ) (S T : Word) : trim a (S+T)=trim a S+trim a T := by
  simp [trim]

theorem trim_atom (a : ℕ) (x : Letter) :
    trim a (atom x) = if live a x then atom x else 0 := by
  simp [trim,atom,Multiset.filter_singleton]

theorem trim_pad (a : ℕ) (x : Letter) : Pad a (trim a (pair x)) := by
  have he : live a (opposite x) ↔ live a x := by cases x <;> rfl
  by_cases h : live a x
  · rw [pair,trim_add,trim_atom,trim_atom,ite_eq_left h,ite_eq_left (he.mpr h)]
    exact .duo h
  rw [pair,trim_add,trim_atom,trim_atom,ite_eq_right h,ite_eq_right (mt he.mp h),zero_add]
  exact .nil

theorem trim_gate (i : Key a) (b : Bool) : trim a (gate i b)=gate i b := by
  have he := i.1.isLt
  have hj := i.2.isLt
  have h1 : live a (node b (i.1.val+1) i.2.val) := ⟨he,by rw [pow_succ];omega⟩
  have h2 : live a (node b (i.1.val+1) (i.2.val+2^i.1.val)) := ⟨he,by rw [pow_succ];omega⟩
  have h3 : live a (node (!b) i.1.val i.2.val) := ⟨he.le,hj⟩
  have h4 : live a half := trivial
  simp only [gate,cell,split,trim_add,trim_atom,ite_eq_left h1,ite_eq_left h2,ite_eq_left h3,ite_eq_left h4]

end CellCost
end
end KSFinal
