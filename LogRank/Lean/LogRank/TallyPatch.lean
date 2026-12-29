module

public import LogRank.TallySub

/-! Rank capacity per node and the exact left and right split of a restricted protocol. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Tally

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}


variable {f : X → Y → Bool} {R A I : Finset X} {C B J : Finset Y}

theorem patch_in (hp : Relay.Patch f R C c) (ha : A ⊆ R) (hb : B ⊆ C) :
    Relay.Patch f A B c := by
  obtain ⟨P,d,e⟩ := hp
  exact ⟨P,d,fun x hx y hy => e x (ha hx) y (hb hy)⟩

theorem on_cut (hp : Relay.Patch f R C c) :
    Computes (Subtable.cut f R C) c := by
  obtain ⟨P,d,e⟩ := hp
  obtain ⟨Q,hq,hh⟩ := pull_protocol P (Subtype.val : R → X) (Subtype.val : C → Y)
  exact ⟨Q,funext fun i => funext fun j => (hh _ _).trans (e _ i.property _ j.property),
    hq.trans_le d⟩

theorem of_cut (hp : Computes (Subtable.cut f R C) c) :
    Relay.Patch f R C c := by
  by_cases hr : R.Nonempty
  · by_cases hc : C.Nonempty
    · have hv := Relay.on_image (f := f) hr hc id id hp
      simpa using hv
    rw [not_nonempty_iff_eq_empty.mp hc]
    exact Polar.empty _ _ _
  rw [not_nonempty_iff_eq_empty.mp hr]
  exact Polar.transpose (Polar.empty (Function.swap f) C c)

/-- The sum of the two color ranks is charged to a single leaf set. -/
theorem capacity (hp : Relay.Patch f R C (t+1)) : dim f R C ≤ 2^t := by
  have hu := Evasive.total (on_cut hp)
  have hl := Evasive.rank_twice (Subtable.cut f R C)
  rw [pow_succ] at hu
  unfold dim
  omega

theorem small_patch (hh : dim f R C ≤ 1) : Relay.Patch f R C 2 := by
  rw [dim,matrix_eq] at hh
  exact of_cut ((computes_rank_succ _).weaken (by omega))

theorem join (hp : Relay.Patch f R C c) (hq : Relay.Patch f A B c) :
    Relay.Patch f (R ∪ A) (C ∩ B) (c+1) :=
  Polar.transpose (Polar.glue (Polar.transpose hp) (Polar.transpose hq))

def Divide (f : X → Y → Bool) (R : Finset X) (C : Finset Y) (c : ℕ) : Prop :=
  ∃ A B, Disjoint A B ∧ A ∪ B = R ∧ Relay.Patch f A C c ∧ Relay.Patch f B C c

theorem split (hp : Relay.Patch f R C (c+1)) :
    Divide f R C c ∨ Divide (Function.swap f) C R c := by
  obtain ⟨P,hd,he⟩ := hp
  cases P with
  | leaf b =>
    exact .inl ⟨R,∅,disjoint_empty_right _,union_empty _,
      ⟨.leaf b,Nat.zero_le _,he⟩,Polar.transpose (Polar.empty (Function.swap f) _ _)⟩
  | sendLeft p q =>
    rw [Protocol.depth,add_comm 1,Nat.add_le_add_iff_right,max_le_iff] at hd
    let U := R.filter fun x => p x = false
    left
    refine ⟨U,R \ U,disjoint_sdiff_self_right,
      union_sdiff_of_subset (filter_subset _ _),⟨q false,hd.1,?_⟩,⟨q true,hd.2,?_⟩⟩
    · intro x hx y hy
      obtain ⟨hx,hp⟩ := mem_filter.mp hx
      simpa only [Protocol.eval,hp] using he x hx y hy
    · intro x hx y hy
      obtain ⟨hx,hy'⟩ := mem_sdiff.mp hx
      have h : p x = true := Bool.eq_true_of_not_eq_false
        (fun h => hy' (mem_filter.mpr ⟨hx,h⟩))
      simpa only [Protocol.eval,h] using he x hx y hy
  | sendRight p q =>
    rw [Protocol.depth,add_comm 1,Nat.add_le_add_iff_right,max_le_iff] at hd
    let U := C.filter fun y => p y = false
    right
    refine ⟨U,C \ U,disjoint_sdiff_self_right,
      union_sdiff_of_subset (filter_subset _ _),Polar.transpose ⟨q false,hd.1,?_⟩,
      Polar.transpose ⟨q true,hd.2,?_⟩⟩
    · intro x hx y hy
      obtain ⟨hy,hp⟩ := mem_filter.mp hy
      simpa only [Protocol.eval,hp] using he x hx y hy
    · intro x hx y hy
      obtain ⟨hy,hx'⟩ := mem_sdiff.mp hy
      have h : p y = true := Bool.eq_true_of_not_eq_false
        (fun h => hx' (mem_filter.mpr ⟨hy,h⟩))
      simpa only [Protocol.eval,h] using he x hx y hy

end LogRank.Tally
