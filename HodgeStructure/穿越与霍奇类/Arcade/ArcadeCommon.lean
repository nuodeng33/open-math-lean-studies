import ArcadeTransfer
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Module.Basic
namespace AbelSurface
open Finset

variable {B C H : Type*} [AddCommGroup B] [AddCommGroup C] [AddCommGroup H]

theorem double_span (u : C) (split : ∀ t : C, ∃ y : C, ∃ z : ℤ, t = y + z • u ∧ y+y = 0)
    (t : C) : ∃ z : ℤ, t+t = z • (u+u) := by
  obtain ⟨y,z,e,h⟩ := split t
  refine ⟨z,?_⟩
  rw [e,add_add_add_comm,h,zero_add,smul_add]

theorem uniform_remainder (q : B →+ C) (u : C) (w : B) (hw : q w = u+u)
    (split : ∀ t : C, ∃ y : C, ∃ z : ℤ, t = y + z • u ∧ y+y = 0)
    (b : Fin 6 → B)
    (diff : ∀ i, q (b i-b 0) = 0)
    (par : ∃ v : C, q (b 0) = v+v) :
    ∃ z : ℤ, ∀ i, q (b i-z • w) = 0 := by
  obtain ⟨v,hv⟩ := par
  obtain ⟨z,hz⟩ := double_span u split v
  refine ⟨z,?_⟩
  intro i
  have h := diff i
  rw [map_sub,hv,hz] at h
  rwa [map_sub,map_zsmul,hw]

theorem six_reduction (q : B →+ C) (u : C) (w : B) (hw : q w = u+u)
    (split : ∀ t : C, ∃ y : C, ∃ z : ℤ, t = y + z • u ∧ y+y = 0)
    (b : Fin 6 → B)
    (diff : ∀ i, q (b i-b 0) = 0)
    (par : ∃ v : C, q (b 0) = v+v)
    (f : Fin 6 → B →+ H) (A : AddSubgroup H)
    (five : ∀ i v, q v = 0 → f i v ∈ A)
    (large : (∑ i, f i w) ∈ A) :
    (∑ i, f i (b i)) ∈ A := by
  obtain ⟨z,hz⟩ := uniform_remainder q u w hw split b diff par
  have he : (∑ i, f i (b i - z • w)) ∈ A :=
    A.sum_mem fun i _ => five i _ (hz i)
  simp only [map_sub,map_zsmul,sum_sub_distrib,←smul_sum] at he
  have h := A.add_mem he (A.zsmul_mem large z)
  rwa [sub_add_cancel] at h

end AbelSurface
