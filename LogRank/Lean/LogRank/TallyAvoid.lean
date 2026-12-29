module

public import LogRank.TallyTree
public import LogRank.TallyVolume

/-! Require prescribed original inputs while taking the restriction. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Tally

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

variable {f : X → Y → Bool} {R I U : Finset X} {C J V : Finset Y}

theorem positions [Fintype X] (hx : k ≤ Fintype.card X) (hr : R.card ≤ k) :
    ∃ (l : Fin k ↪ X) (a : ↥R → Fin k), ∀ i, l (a i) = i.val := by
  obtain ⟨A,ha,_,he⟩ := exists_subsuperset_card_eq (subset_univ R) hr (by simpa using hx)
  let p := Fintype.equivFinOfCardEq (show Fintype.card ↥A = k by simpa using he)
  let g : ↥R → ↥A := fun i => ⟨i.val,ha i.property⟩
  refine ⟨p.symm.toEmbedding.trans (Function.Embedding.subtype _),p ∘ g,fun i => ?_⟩
  change (p.symm (p (g i))).val = i.val
  rw [p.symm_apply_apply]

/-- No maximum-cost square containing all the required inputs. -/
def Miss (f : X → Y → Bool) (U : Finset X) (V : Finset Y) (n : ℕ) :=
  ∀ (l : Fin (2^n) ↪ X) (e : Fin (2^n) ↪ Y),
    (↑U : Set X) ⊆ Set.range l → (↑V : Set Y) ⊆ Set.range e →
    detCommComplexity (fun i j => f (l i) (e j)) ≤ n

def Found (f : X → Y → Bool) (U : Finset X) (V : Finset Y) (n : ℕ) :=
  ∃ (l : Fin (2^n) ↪ X) (e : Fin (2^n) ↪ Y),
    (↑U : Set X) ⊆ Set.range l ∧ (↑V : Set Y) ⊆ Set.range e ∧
    detCommComplexity (fun i j => f (l i) (e j)) = n+1

theorem found_iff : Found f U V n ↔ ¬ Miss f U V n := by
  refine ⟨?_,fun hh => ?_⟩
  · rintro ⟨l,e,hl,he,hc⟩ h
    exact Nat.not_succ_le_self _ (hc.symm.trans_le (h l e hl he))
  unfold Miss at hh
  push Not at hh
  obtain ⟨l,e,hl,he,hd⟩ := hh
  exact ⟨l,e,hl,he,le_antisymm (Evasive.upper _) hd⟩

variable [Fintype X] [Fintype Y]

theorem Miss.patch (h : Miss f U V n)
    (hx : 2^n ≤ Fintype.card X) (hy : 2^n ≤ Fintype.card Y)
    (hi : U ⊆ I) (hj : V ⊆ J) (hr : I.card ≤ 2^n) (hc : J.card ≤ 2^n) :
    Relay.Patch f I J n := by
  obtain ⟨l,a,ha⟩ := positions hx hr
  obtain ⟨e,b,hb⟩ := positions hy hc
  have hd := h l e (fun x i => ⟨_,ha ⟨x,hi i⟩⟩) (fun y j => ⟨_,hb ⟨y,hj j⟩⟩)
  have hv := ((computes_iff _).mpr hd).pullInputs a b
  simp only [ha,hb] at hv
  exact of_cut hv

/-- Prescribed inputs on both sides include an arbitrary full-rank corner.
The remaining m free paired positions pay for all subsequent read requests. -/
structure Request (f : X → Y → Bool) (U : Finset X) (V : Finset Y)
    (t m b : ℕ) : Prop where
  initial : ∃ I J, Frame f univ univ I J ∧ I ⊆ U ∧ J ⊆ V ∧
    reads t I.card < m ∧ bill (t+1) t I.card ≤ b * (m-reads t I.card)
  smallX : U.card + m ≤ 2^(t+1)
  smallY : V.card + m ≤ 2^(t+1)
  valid : ∀ (R : Finset X) (C : Finset Y), U ⊆ R → V ⊆ C →
    R.card ≤ 2^(t+1) → C.card ≤ 2^(t+1) → Relay.Patch f R C (t+1)

end LogRank.Tally
