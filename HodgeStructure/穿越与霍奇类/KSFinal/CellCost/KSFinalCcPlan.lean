import KSFinalCcTrim

namespace KSFinal
noncomputable section
namespace CellCost
open Dyadic.Fermat Dyadic.Fermat.Letter

variable {a : ℕ}

def Plan (S : Word) (p q : Counts a) : Prop := Compatible a S (output p q)

variable {S T : Word} {p q u v : Counts a}

theorem plan_pad (h : Pad a S) : Plan S (0:Counts a) 0 := by
  rw [Plan,output_zero]
  exact ⟨0,S,.nil,h,by simp⟩

theorem plan_single (b : Bool) (i : Key a) : ∃ p q : Counts a, Plan (gate i b) p q := by
  cases b
  · refine ⟨delta i,0,?_⟩
    rw [Plan,(output_one i).1]
    exact Compatible.refl _ _
  refine ⟨0,delta i,?_⟩
  rw [Plan,(output_one i).2]
  exact Compatible.refl _ _

theorem Plan.add (h : Plan S p q) (g : Plan T u v) : Plan (S+T) (p+u) (q+v) := by
  rw [Plan,output_add]
  exact Compatible.add h g

theorem Plan.balance (h : Plan S p q) (k : Key a) :
    flux k S=(p k:ℤ)-(q k:ℤ) :=
  (Compatible.same h k).trans (output_flux p q k)

theorem Plan.cancel (h : Plan (S+T) p q) (g : Pad a T) : Plan S p q :=
  (Compatible.pad S g).flip.trans h

theorem trim_plan (h : Makes a S) : ∃ p q : Counts a, Plan (trim a S) p q := by
  induction h with
  | nil =>
    rw [trim_fixed (by simp)]
    exact ⟨0,0,plan_pad .nil⟩
  | duo x => exact ⟨0,0,plan_pad (trim_pad a x)⟩
  | @four b e he j hj =>
    let i : Key a := ⟨⟨e,he⟩,⟨j,hj⟩⟩
    change ∃ p q : Counts a, Plan (trim a (gate i b)) p q
    rw [trim_gate]
    exact plan_single b i
  | add _ _ h1 h2 =>
    obtain ⟨p,q,hp⟩ := h1
    obtain ⟨u,v,hu⟩ := h2
    rw [trim_add]
    exact ⟨_,_,hp.add hu⟩
  | cancel x _ he =>
    obtain ⟨p,q,hp⟩ := he
    rw [trim_add] at hp
    exact ⟨_,_,hp.cancel (trim_pad a x)⟩

theorem plan_of_makes (hl : ∀ x∈S, live a x) (h : Makes a S) :
    ∃ p q : Counts a, Plan S p q := by
  simpa only [trim_fixed hl] using trim_plan h

end CellCost
end
end KSFinal
