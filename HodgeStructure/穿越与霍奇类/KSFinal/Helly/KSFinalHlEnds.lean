import KSFinalHlExact

namespace KSFinal
noncomputable section
namespace Helly
open Surface CellCost Dyadic.Fermat Dyadic.Fermat.Letter

open scoped Classical

variable {a : ℕ} {ι : Type}

/-- At M=4 the internal tree is empty. -/
theorem no_paid {S : Word} {n : ℕ} (h : Best 0 S n) : n=0 := by
  obtain ⟨t,_,ht⟩ := (optimal (show Build 0 S n from h.1)).mp h
  have hu : (Finset.univ:Finset (Key 0))=∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro i _
    exact Fin.elim0 i.1
  rw [goal,score,hu,Finset.sum_empty] at ht
  omega

theorem empty_level : IsLeast {h | Sufficient 0 h} 0 := by
  refine ⟨?_,fun _ _ => Nat.zero_le _⟩
  intro ι I S n hb _
  refine ⟨build_all (fun i hi => (hb i hi).1),?_⟩
  intro m _
  rw [Finset.sum_eq_zero (fun i hi => no_paid (hb i hi))]
  exact Nat.zero_le _

def post : Key 1 := ⟨⟨0,by decide⟩,⟨0,by decide⟩⟩

theorem small_unit (b : Bool) : Best 1 (gate post b) 1 := by
  let t : Value 1 := fun _ => multiplier b
  apply (optimal (simple post b)).mpr
  have ht : Test t := by
    refine ⟨fun _ => (color_abs b).le,?_⟩
    intro i j h
    have := h.strict
    omega
  exact ⟨t,ht,by rw [goal,unit_read,unit_score,Int.natCast_one];exact color_square b⟩

theorem single_level : IsLeast {h | Sufficient 1 h} 2 := by
  refine ⟨upper 1,?_⟩
  intro m hm
  by_contra! hh
  let S := fun b : Bool => gate post b
  have he := (show Sufficient 1 m from hm) Finset.univ S (fun _ => 1)
    (fun b _ => small_unit b) (by
      intro J _ hc
      have hj : J.card=0 ∨ J.card=1 := by omega
      rcases hj with h|h
      · rw [Finset.card_eq_zero.mp h,Finset.sum_empty,Finset.sum_empty]
        exact ⟨Build.nil,fun _ _ => Nat.zero_le _⟩
      obtain ⟨b,rfl⟩ := Finset.card_eq_one.mp h
      simpa using small_unit b)
  have ht : Build 1 (∑ b,S b) 0 := by
    rw [Fintype.sum_bool,add_comm]
    exact pad_build (opposite_gates post)
  have hx := he.2 ht
  simp at hx

end Helly
end
end KSFinal
