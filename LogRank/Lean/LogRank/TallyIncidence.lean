module

public import LogRank.TallyIdentity

/-! Select actual clique and stable-set labels, requiring all singleton inputs to survive. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Tally

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}


variable {f : X → Y → Bool} {L : X → Set (Fin r)} {B : Y → Set (Fin r)}

/-- The same r singleton tests separate both label sets. -/
theorem separate (p : Unique f L B) (hl : Function.Injective L) (hb : Function.Injective B)
    (hu : ∀ i, ∃ x, L x = {i}) (hv : ∀ i, ∃ y, B y = {i}) :
    Function.Injective f ∧ Function.Injective (Function.swap f) := by
  constructor
  · intro x x' h
    apply hl
    ext i
    obtain ⟨y,hy⟩ := hv i
    have ht : (f x y = true) ↔ f x' y = true := by rw [h]
    simpa only [p.accept,hy,Set.mem_singleton_iff,exists_eq_right] using ht
  intro y y' h
  apply hb
  ext i
  obtain ⟨x,hx⟩ := hu i
  have ht : (f x y = true) ↔ f x y' = true := by
    rw [show f x y = f x y' from congrFun h x]
  simpa only [p.accept,hx,Set.mem_singleton_iff,exists_eq_left] using ht

/-- Simultaneous properties of a single selected matrix. The 1-entries
split into r disjoint rectangles, while even an overlapping cover
of these entries needs at least r rectangles. -/
structure Exhibit (F : Fin (2^n) → Fin (2^n) → Bool) (r : ℕ) : Prop where
  depth : detCommComplexity F = n+1
  rank : (commMatrix F).rank = r
  width : PolygonXC.Width (bitMatrix F) r
  noSmaller : ∀ k, PolygonXC.Width (bitMatrix F) k → r ≤ k
  partition : ∃ L B, Unique (r := r) F L B
  one : ∀ k, Covers F true k ↔ r ≤ k
  rows : Function.Injective F
  cols : Function.Injective (Function.swap F)
  identity : ∃ (u v : Fin r ↪ Fin (2^n)), ∀ i j, F (u i) (v j) = decide (i=j)

theorem exhibit {F : Fin (2^n) → Fin (2^n) → Bool}
    {L B : Fin (2^n) → Set (Fin r)} (p : Unique F L B)
    (hl : Function.Injective L) (hb : Function.Injective B)
    (hu : ∀ i, ∃ x, L x = {i}) (hv : ∀ i, ∃ y, B y = {i})
    (hd : detCommComplexity F = n+1) : Exhibit F r := by
  obtain ⟨h₁,h₂⟩ := separate p hl hb hu hv
  choose u hU using hu
  choose v hV using hv
  have hh : ∀ i j, F (u i) (v j) = decide (i=j) := by
    intro i j
    apply Bool.eq_iff_iff.mpr
    simp [p.accept,hU,hV]
  obtain ⟨hi,hj⟩ := diag_inj hh
  have he := diag_rank hh
  exact ⟨hd,le_antisymm (width_rank p.width) he,p.width,fun _ hw => he.trans (width_rank hw),
    ⟨L,B,p⟩,fun _ => ⟨diag_bound hh,p.cover.mono⟩,h₁,h₂,⟨u,hi⟩,⟨v,hj⟩,hh⟩

theorem in_range {g : Fin r → X} {e : Fin m ↪ X}
    (h : (↑(univ.image g) : Set X) ⊆ Set.range e) (i : Fin r) : g i ∈ Set.range e :=
  h (mem_image_of_mem _ (mem_univ _))

theorem Graph.select {G : Graph r}
    (hn : 0 < n) (hr : r ≤ 2^n)
    (ha : ¬ Covers G.meet false (2^(4*n+6))) :
    ∃ (l : Fin (2^n) ↪ G.Clique) (e : Fin (2^n) ↪ G.Stable),
      (∀ i, G.left i ∈ Set.range l) ∧ (∀ i, G.right i ∈ Set.range e) ∧
      Exhibit (fun i j => G.meet (l i) (e j)) r := by
  obtain ⟨p,hcard⟩ := diag_frame G.diag G.unique.width
  obtain ⟨l,e,hl,he,hd⟩ := through hn ha p (hcard.trans_le hr)
  have h₁ (i : Fin r) : G.left i ∈ Set.range l := in_range hl i
  have h₂ (i : Fin r) : G.right i ∈ Set.range e := in_range he i
  refine ⟨l,e,h₁,h₂,exhibit (L := fun i => (l i).val) (B := fun j => (e j).val)
    ⟨fun i j => G.unique.accept _ _,fun i j => G.unique.atMost _ _⟩
    (Subtype.val_injective.comp l.injective) (Subtype.val_injective.comp e.injective) ?_ ?_ hd⟩
  · intro i
    obtain ⟨j,hj⟩ := h₁ i
    exact ⟨j,congrArg Subtype.val hj⟩
  intro i
  obtain ⟨j,hj⟩ := h₂ i
  exact ⟨j,congrArg Subtype.val hj⟩

end LogRank.Tally
