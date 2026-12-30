import KSFinalDyBranches

namespace KSFinal
noncomputable section
namespace Dyadic
open Polynomial CycleRead

namespace Eight


def missing (T : Table) := valid T ∧ ∃ i, T i=0

def generated : Submodule ℤ Table := Submodule.span ℤ {T | missing T}

theorem parity (T : Table) (ht : valid T) (i : Fin 3) :
    U T i % 2 = U T 2 % 2 ∧ V T i % 2 = U T 2 % 2 := by
  unfold valid U V at ht
  unfold U V
  have hs : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2 := by decide +kernel
  rcases hs i with rfl|rfl|rfl <;> omega

theorem missing_even (T : Table) (ht : missing T) : 2∣U T 2 := by
  obtain ⟨h,i,hi⟩ := ht
  have he := (parity T h i).1
  have hz : U T i=0 := by simp [U,hi]
  omega

def readZero : Submodule ℤ Table where
  carrier := {T | 2∣U T 2}
  zero_mem' := by simp [U]
  add_mem' := by
    intro T S ht hs
    change 2∣U (T+S) 2
    rw [show U (T+S) 2=U T 2+U S 2 by simp only [U,Pi.add_apply];ring]
    exact dvd_add ht hs
  smul_mem' := by
    intro c T ht
    change 2∣U (c • T) 2
    rw [show U (c • T) 2=c*U T 2 by simp only [U,Pi.smul_apply,smul_eq_mul];ring]
    exact dvd_mul_of_dvd_right ht c

theorem all_even : generated ≤ readZero :=
  Submodule.span_le.mpr fun T ht => missing_even T ht

def block01 (T : Table) : Table :=
  let u := U T 1 / 2
  let v := V T 1 / 2
  ![![-u+2*v-T 0 2,-u-2*v-T 0 2,T 0 2],T 1,0]

theorem coordinates (T : Table) : block01 T 1=T 1 ∧ block01 T 2=0 ∧
    block01 T 0 2=T 0 2 := ⟨rfl,rfl,rfl⟩

theorem erase_two (T : Table) (ht : valid T) (hr : 2∣U T 2) :
    missing (block01 T) ∧ missing (T-block01 T) := by
  obtain ⟨h1,h2,_⟩ := coordinates T
  have hh := parity T ht 1
  refine ⟨⟨?_,2,h2⟩,⟨?_,1,by rw [Pi.sub_apply,h1,sub_self]⟩⟩
  all_goals
    simp only [valid,U,V,block01,Pi.sub_apply] at ht hr hh ⊢
    norm_num
    constructor <;> omega

theorem exact_eight (T : Table) (ht : physical T false=0 ∧ physical T true=0) :
    T∈generated ↔ 2∣T 2 0+T 2 1 := by
  have he : 2∣U T 2 ↔ 2∣T 2 0+T 2 1 := by unfold U;omega
  rw [← he]
  refine ⟨fun h => all_even h,?_⟩
  intro hr
  obtain ⟨ha,hb⟩ := erase_two T ((conditions T).mp ht) hr
  have ha' : block01 T∈generated := Submodule.subset_span ha
  have hb' : T-block01 T∈generated := Submodule.subset_span hb
  simpa using generated.add_mem hb' ha'

end Eight

end Dyadic
end
end KSFinal
