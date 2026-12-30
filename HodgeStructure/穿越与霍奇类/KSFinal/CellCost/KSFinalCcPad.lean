import KSFinalCcFlux

namespace KSFinal
noncomputable section
namespace CellCost
open Dyadic.Fermat Dyadic.Fermat.Letter

variable {a : ℕ}

/-- A free auxiliary word uses only actual letters of this conductor. -/
inductive Pad (a : ℕ) : Word → Prop
  | nil : Pad a 0
  | duo {x : Letter} : live a x → Pad a (pair x)
  | add {S T : Word} : Pad a S → Pad a T → Pad a (S+T)

variable {S T U : Word}

theorem Pad.zero_flux (h : Pad a S) (k : Key a) : flux k S=0 := by
  induction h with
  | nil => exact map_zero _
  | duo _ => exact free_charge _ _
  | add _ _ hs ht => rw [map_add,hs,ht,zero_add]

theorem Pad.scale (h : Pad a S) (n : ℕ) : Pad a (n • S) := by
  induction n with
  | zero => rw [zero_smul];exact .nil
  | succ n ih => rw [succ_nsmul];exact .add ih h

theorem Pad.total {ι : Type} [Fintype ι] {W : ι→Word} (h : ∀ i, Pad a (W i)) :
    Pad a (∑ i, W i) := by
  classical
  have he : ∀ s : Finset ι, Pad a (∑ i∈s,W i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty];exact .nil
    | @insert i t hi ih => rw [Finset.sum_insert hi];exact .add (h i) ih
  exact he Finset.univ

/-- Positive assembly, with one removal and one addition of a free pad. -/
def Compatible (a : ℕ) (S T : Word) : Prop :=
  ∃ A B : Word, Pad a A ∧ Pad a B ∧ S+A=T+B

theorem Compatible.refl (a : ℕ) (S : Word) : Compatible a S S := ⟨0,0,.nil,.nil,rfl⟩

theorem Compatible.flip (h : Compatible a S T) : Compatible a T S := by
  obtain ⟨A,B,hA,hB,e⟩ := h
  exact ⟨B,A,hB,hA,e.symm⟩

theorem Compatible.trans (h : Compatible a S T) (g : Compatible a T U) :
    Compatible a S U := by
  obtain ⟨A,B,hA,hB,e⟩ := h
  obtain ⟨C,D,hC,hD,d⟩ := g
  refine ⟨A+C,D+B,.add hA hC,.add hD hB,?_⟩
  rw [← add_assoc,e,add_right_comm,d,add_assoc]

theorem Compatible.add {R : Word} (h : Compatible a S T) (g : Compatible a R U) :
    Compatible a (S+R) (T+U) := by
  obtain ⟨A,B,hA,hB,e⟩ := h
  obtain ⟨C,D,hC,hD,d⟩ := g
  refine ⟨A+C,B+D,.add hA hC,.add hB hD,?_⟩
  rw [add_add_add_comm,e,d,add_add_add_comm]

theorem Compatible.pad (S : Word) (h : Pad a T) : Compatible a (S+T) S :=
  ⟨0,T,.nil,h,add_zero _⟩

theorem Compatible.same (h : Compatible a S T) (k : Key a) : flux k S=flux k T := by
  obtain ⟨A,B,hA,hB,e⟩ := h
  have hh := congrArg (flux k) e
  rwa [map_add,map_add,hA.zero_flux k,hB.zero_flux k,add_zero,add_zero] at hh

end CellCost
end
end KSFinal
