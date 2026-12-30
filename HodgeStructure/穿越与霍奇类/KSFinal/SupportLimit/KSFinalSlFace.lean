import KSFinalSlEndpoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

namespace KSFinal
namespace SupportLimit

open Finset

variable {E : Type*} [AddCommGroup E] [Module ℚ E]

structure Effective (E : Type*) [AddCommGroup E] [Module ℚ E] where
  mem : E → Prop
  add : ∀ {x y}, mem x → mem y → mem (x+y)
  scale : ∀ {r : ℚ} {x}, 0 ≤ r → mem x → mem (r • x)
  zero : mem 0

namespace Effective
variable (C : Effective E)

def covered (b x : E) := ∃ r : ℚ, 0 ≤ r ∧ C.mem (r • b + x) ∧ C.mem (r • b - x)

theorem in_segment (b x : E) (p : C.covered b x) (a : ℚ) : C.covered b (a • x) := by
  obtain ⟨r,l,h,k⟩ := p
  rcases le_total 0 a with u|u
  · refine ⟨a*r,mul_nonneg u l,?_,?_⟩
    · simpa [smul_add,smul_smul] using C.scale u h
    simpa [smul_sub,smul_smul] using C.scale u k
  have f := neg_nonneg.mpr u
  refine ⟨(-a)*r,mul_nonneg f l,?_,?_⟩
  · have v := C.scale f k
    rwa [smul_sub,smul_smul,neg_smul,sub_neg_eq_add] at v
  have v := C.scale f h
  rwa [smul_add,smul_smul,neg_smul,← sub_eq_add_neg] at v

def face (b : E) : Submodule ℚ E where
  carrier := {x | C.covered b x}
  zero_mem' := ⟨0,le_rfl,by simpa using C.zero,by simpa using C.zero⟩
  add_mem' := by
    rintro x y ⟨r,a,p,q⟩ ⟨s,c,u,v⟩
    exact ⟨r+s,add_nonneg a c,by rw [add_smul,add_add_add_comm]; exact C.add p u,
      by rw [add_smul,add_sub_add_comm]; exact C.add q v⟩
  smul_mem' := fun a x h => C.in_segment b x h a

theorem positive {b x : E} (p : C.mem b) (q : x ∈ C.face b) :
    ∃ r : ℚ, 0 < r ∧ C.mem (r • b + x) ∧ C.mem (r • b - x) := by
  obtain ⟨r,h,a,c⟩ := q
  refine ⟨1+r,by linarith,?_,?_⟩
  · rw [add_smul,one_smul,add_assoc]
    exact C.add p a
  rw [add_smul,one_smul,add_sub_assoc]
  exact C.add p c

theorem sum_mem {I : Type*} (s : Finset I) (x : I → E)
    (h : ∀ i, C.mem (x i)) : C.mem (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using C.zero
  | @insert i s v ih => rw [sum_insert v]; exact C.add (h i) ih

theorem supports {I : Type*} [Fintype I] {x : I → E}
    (h : ∀ i, C.mem (x i)) {b : E} (e : ∑ i, x i = b) :
    Submodule.span ℚ (Set.range x) ≤ C.face b := by
  classical
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  refine ⟨1,by decide,?_,?_⟩
  · rw [one_smul,← e]
    exact C.add (C.sum_mem _ _ h) (h _)
  rw [one_smul,← e,← sum_erase_add _ _ (mem_univ i),add_sub_cancel_right]
  exact C.sum_mem _ _ h

end Effective

end SupportLimit
end KSFinal
