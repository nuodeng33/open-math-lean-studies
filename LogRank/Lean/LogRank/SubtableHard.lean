module

public import LogRank.SubtableMissing

/-! A hard restriction with two independent exceptional sets. All pairs of nonexceptional samples retain the depth lower bound. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Subtable

open Finset Matrix LogRankConjecture Relay
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

variable [Fintype X] [Fintype Y] {f : X → Y → Bool}

def Exceptional (m : ℕ) (S : Finset (Fin m → X)) :=
  2^(m/32)*S.card < Fintype.card (Fin m → X)

def Hard (f : X → Y → Bool) (m c : ℕ) :=
  ∃ (U : Finset X) (V : Finset Y), U.Nonempty ∧ V.Nonempty ∧
    ∃ (S : Finset (Fin m → ↥U)) (T : Finset (Fin m → ↥V)), Exceptional m S ∧
      Exceptional m T ∧ ∀ l ∉ S, ∀ e ∉ T,
        c < detCommComplexity (fun i j => f (l i).val (e j).val)

theorem hard (hr : (commMatrix f).rank ≤ r)
    (hh : c+2*min c (Nat.log 2 (commMatrix f).rank) < detCommComplexity f) :
    Hard f (width r c) c := by
  obtain ⟨U,V,hu,hv,hn⟩ := missing hh
  let : Nonempty ↥U := hu.to_subtype
  let : Nonempty ↥V := hv.to_subtype
  let g := fun i : U => fun j : V => f i.val j.val
  have hg : (commMatrix g).rank ≤ r :=
    (rank_pullInputs f (Subtype.val : U → X) (Subtype.val : V → Y)).trans hr
  refine ⟨U,V,hu,hv,_,_,few_fails g r c,few_fails (Function.swap g) r c,?_⟩
  intro l hl e he
  apply lt_of_not_ge
  intro hc
  exact hn (sampled hg hl he ((computes_min _).weaken hc))

omit [Fintype X] [Fintype Y] in
theorem Hard.one (h : Hard f m c) :
    ∃ (l : Fin m → X) (e : Fin m → Y),
      c < detCommComplexity (fun i j => f (l i) (e j)) := by
  obtain ⟨U,V,hu,hv,S,T,hs,ht,hx⟩ := h
  let : Nonempty ↥U := hu.to_subtype
  let : Nonempty ↥V := hv.to_subtype
  obtain ⟨l,hl⟩ := outside hs
  obtain ⟨e,he⟩ := outside ht
  exact ⟨fun i => (l i).val,fun j => (e j).val,hx _ hl _ he⟩

end LogRank.Subtable
