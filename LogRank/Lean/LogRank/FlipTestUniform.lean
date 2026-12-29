module

public import LogRank.FlipTestProfile

/-! Maximum depth after arbitrary changes on two lists of short tags, signed low-rank changes or low binary-rank masks. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.FlipTest

open Finset Matrix LogRankConjecture
open scoped Classical
open Tally PairedSample
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

variable {N a p u g s : ℕ}

def Resistant (F : X → Y → Bool) (n d : ℕ) : Prop :=
  ∀ (H : Grid d) (u : X → Fin (2^d)) (v : Y → Fin (2^d)),
    detCommComplexity (mask F H u v) = n+1

/-- The same square resists every choice of sublist and every table
on d-bit tags, including choices made after restriction. -/
def Uniform (F : Fin (2^a) → Fin (2^a) → Bool) (r : ℕ) :=
  ∀ {n d m : ℕ}, Range a r n d m → ∀ i : Fin m ↪ Fin (2^a),
    Resistant (fun x y => F (i x) (i y)) n d

variable {F : X → Y → Bool}

theorem Resistant.depth (h : Resistant F n d) : detCommComplexity F = n+1 := by
  let H : Grid d := fun _ _ => false
  let j : Fin (2^d) := ⟨0,Nat.two_pow_pos _⟩
  have he : mask F H (fun _ => j) (fun _ => j) = F := by
    funext x y
    simp [mask,H]
  exact he ▸ h H (fun _ => j) (fun _ => j)

theorem Resistant.pull [Fintype X] [Fintype Y] {G : I → J → Bool} [Fintype I] [Fintype J]
    (h : Resistant F n d) (hx : Fintype.card I ≤ 2^n)
    (i : X → I) (j : Y → J) (he : ∀ x y, F x y = G (i x) (j y)) :
    Resistant G n d := by
  intro H u v
  refine le_antisymm
    (computes_row_count _ ((Fintype.card_range_le _).trans hx)).cost_le ?_
  have hh := ((computes_min (mask G H u v)).pullInputs i j).cost_le
  rw [← h H (u ∘ i) (v ∘ j)]
  have heq : mask F H (u ∘ i) (v ∘ j) =
      (fun x y => mask G H u v (i x) (j y)) := by
    funext x y
    simp only [mask,he,Function.comp_apply]
  rw [heq]
  exact hh

variable [Fintype X] [Fintype Y] {G : X → Y → Bool}

theorem Resistant.parity_rank (h : Resistant F n d)
    (he : (parity (fun x y => F x y ^^ G x y)).rank ≤ d) :
    detCommComplexity G = n+1 := by
  obtain ⟨H,u,v,hg⟩ := represent he
  exact hg.symm ▸ h H u v

theorem Resistant.signed (h : Resistant F n d)
    (he : (commMatrix F - commMatrix G).rank ≤ d) :
    detCommComplexity G = n+1 :=
  h.parity_rank ((cost_change F G).trans he)

theorem Resistant.unsigned (h : Resistant F n d)
    (he : (commMatrix (fun x y => F x y ^^ G x y)).rank ≤ d) :
    detCommComplexity G = n+1 :=
  h.parity_rank ((parity_bound _).trans he)

theorem original {c : Bool} (hr : (commMatrix F).rank ≤ r)
    (h : ExistsPairs F c (scale a)) :
    ∃ (l : Fin (2^a) ↪ X) (e : Fin (2^a) ↪ Y),
      (∀ i, F (l i) (e i) = c) ∧ Uniform (fun x y => F (l x) (e y)) r := by
  obtain ⟨Z,inst,hn,l,e,hp⟩ := h
  obtain ⟨w,hl,he,hu⟩ := pick hr hp
  refine ⟨⟨_,hl⟩,⟨_,he⟩,fun i => hp.diag (w i),?_⟩
  intro n d m q i H u v
  apply le_antisymm
  · exact (computes_row_count _
      ((Fintype.card_range_le _).trans ((Fintype.card_fin m).le.trans q.sample))).cost_le
  exact Nat.succ_le_of_lt (lt_of_not_ge fun hc =>
    hu q i ⟨H,u,v,(computes_iff _).mpr hc⟩)

end LogRank.FlipTest
