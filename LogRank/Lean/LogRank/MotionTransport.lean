module

public import LogRank.MotionAlternative

/-! The subgroup is public. Different orbits may use different coset representatives. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Motion

open Finset Matrix Compression Moment Periods
open scoped Classical
variable {X Y Z Q : Type} {n k p q t h L d b c u m e r : ℕ}

variable {G I : Type} [AddCommGroup G] [Fintype G] [Fintype I] {χ : I → G → ℝ}
  {H K : AddSubgroup G}
variable {A R : Finset X} {T T' : Finset Q} {f : X → Q × G → Bool}
  {W U S : Finset (Q × G)}

def parent (H : AddSubgroup G) (a : Q → G) (p : Q × H) :=
  (p.1,shift H (a p.1) p.2)

def child (W : Finset (Q × G)) (T : Finset Q) (H : AddSubgroup G) (a : Q → G) :=
  (T ×ˢ univ).filter fun p => parent H a p ∈ W

def along (f : X → Q × G → Bool) (H : AddSubgroup G) (a : Q → G) (x : X) (p : Q × H) :=
  f x (parent H a p)

omit [Fintype G] in
theorem Vertical.along (hf : Vertical f c) (H : AddSubgroup G) (a : Q → G) :
    Vertical (Motion.along f H a) c := by
  intro t
  have h := (hf t.val).pullInputs id (parent H a)
  have he : (fun x p => Translates.change (turn t.val) f x (parent H a p)) =
      Translates.change (turn t) (Motion.along f H a) := by
    funext x p
    simp only [Translates.change,Motion.along,turn,parent,shift,AddSubgroup.coe_add,
      add_left_comm t.val]
  rw [← he]
  exact h

theorem child_size (f : X → Q × G → Bool) (H : AddSubgroup G) (a : Q → G)
    (W : Finset (Q × G)) (T : Finset Q) (A : Finset X) :
    size (along f H a) A (child W T H a) ≤ size f A W := by
  let i (p : child W T H a) : W := ⟨parent H a p,(mem_filter.mp p.property).2⟩
  exact (grid f A W).rank_submatrix_le id i

theorem child_fiber (W : Finset (Q × G)) (H : AddSubgroup G) (a : Q → G)
    {q : Q} (hq : q ∈ T) :
    over (child W T H a) q = window (over W q) H (a q) := by
  ext z
  rw [over_mem,child,mem_filter,mem_product,window,mem_filter,over_mem]
  simp only [mem_univ,hq,true_and,parent,shift]

theorem enter (hG : Spread.Binary G) (hw : Bundle W T b) (ht : T'.Nonempty)
    (hs : T' ⊆ T) (hi : indexAt H e) (hg : ∀ a ∈ T', increases (over W a) H) :
    0 < b ∧ ∃ a, Bundle (child W T' H a) T' (b-1) := by
  have hh (q : Q) : ∃ x : G, q ∈ T' →
      2 * (over W q).card * (points H).card < Fintype.card G * (sectionAt (over W q) H x).card := by
    by_cases h : q ∈ T'
    · obtain ⟨x,hx⟩ := hg _ h
      exact ⟨x,fun _ => hx⟩
    exact ⟨0,fun h' => (h h').elim⟩
  choose a ha using hh
  obtain ⟨q,hq⟩ := ht
  refine ⟨(debit hG (hw.big _ (hs hq)) hi (ha _ hq)).1,a,
    fun _ hh => (mem_product.mp (mem_filter.mp hh).1).1,?_⟩
  intro i h
  rw [child_fiber W H a h]
  exact (debit hG (hw.big _ (hs h)) hi (ha _ h)).2.1

end LogRank.Motion
