module

public import LogRank.ColumnPins

/-! A bit fixed on one side charges at most k columns. In a chosen
branch the other party only needs to match the bit, with no constraint
on how it does so. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Literals

open Finset Profile
variable {X Y : Type} {f : X → Y → Bool} {b : Bool}
  {m n d k r h : ℕ}

variable {U : X → Fin m → Bool} {V : Y → Fin m → Bool}
  {T S : Finset Y} {a : Y → Bool} {t : ℕ}

open scoped Classical in
def node (f : X → Y → Bool) (b : Bool) [Fintype X] [Fintype Y]
    (T : Finset Y) (a : Y → Bool) (S : Finset Y) :=
  (univ : Finset (Cell f b)).filter (fun z => (∀ j ∈ T, f z.val.1 j = a j) ∧ z.val.2 ∈ S)

open scoped Classical in
def bucket (f : X → Y → Bool) (U : X → Fin m → Bool) (V : Y → Fin m → Bool)
    (T : Finset Y) (a : Y → Bool) (S : Finset Y) (i : Fin m) (e : Bool) :=
  S.filter fun y => Live f U T a i ∧ V y i = e

theorem lost (hg : Guards f b (together f b U V)) (h : Full f t)
    (ht : T.card+2 ≤ t) (a : Y → Bool) (S : Finset Y) (v : Fin m → Bool)
    {l : ℕ} (hu : ∀ i, (bucket f U V T a S i (v i)).card ≤ l) :
    S.card ≤ t + m*l := by
  classical
  let B := univ.biUnion fun i => bucket f U V T a S i (v i)
  have hb : B.card ≤ m*l := by simpa using card_biUnion_le_card_mul univ _ l (fun i _ => hu i)
  have he : (S \ (T ∪ B)).card ≤ 1 := by
    apply card_le_one.mpr
    intro y hy z hz
    obtain ⟨hy₁,hy₂⟩ := mem_sdiff.mp hy
    obtain ⟨hz₁,hz₂⟩ := mem_sdiff.mp hz
    apply separate hg h ht (a := a) (fun hy => hy₂ (mem_union_left _ hy))
      (fun hz => hz₂ (mem_union_left _ hz))
    intro i hi
    have hn : V y i ≠ v i := fun hh => hy₂ (mem_union_right _
      (mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨hy₁,hi,hh⟩⟩))
    have hm : V z i ≠ v i := fun hh => hz₂ (mem_union_right _
      (mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨hz₁,hi,hh⟩⟩))
    revert hn hm
    cases V y i <;> cases V z i <;> cases v i <;> simp
  have hc := card_union_le T B
  have hd : S.card ≤ (S \ (T ∪ B)).card + (T ∪ B).card := card_le_card_sdiff_add_card
  omega

variable [Fintype X] [Fintype Y]

theorem descend (hp : Pins f U k) {i : Fin m} (hl : Live f U T a i)
    (v : Bool) (b : Bool) (S : Finset Y) :
    ∃ (D : Finset Y) (w : Y → Bool), D.card ≤ T.card+k ∧
      node f b D w (bucket f U V T a S i v) ⊆ part (together f b U V) (node f b T a S) i v := by
  classical
  obtain ⟨x,hx,he⟩ := hl v
  obtain ⟨R,hr,hu⟩ := hp x i
  refine ⟨T ∪ R,f x,(card_union_le _ _).trans (Nat.add_le_add_left hr _),?_⟩
  intro z hz
  obtain ⟨ht,hh⟩ := (mem_filter.mp hz).2
  obtain ⟨hs,_,hv⟩ := mem_filter.mp hh
  exact mem_part.mpr ⟨mem_filter.mpr ⟨mem_univ _,fun j hj =>
    (ht _ (mem_union_left _ hj)).trans (hx _ hj),hs⟩,
    (hu _ (fun _ hj => ht _ (mem_union_right _ hj))).trans he,hv⟩

end LogRank.Literals
