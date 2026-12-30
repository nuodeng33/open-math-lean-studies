module

public import LogRank.ChoiceMixLines

/-! A constant gate forces a constant coordinate on both sides.
At least one pair has both coordinates constant. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace LogRank.ChoiceTree

open Finset FourTree
variable {X Y : Type} {f : X → Y → Bool}

abbrev Pairs (X : Type) := (X × X) × (X × X)

def step (f : X → Y → Bool) (x : Pairs X) (y : Pairs Y) :=
  gate (f x.1.1 y.2.1) (f x.2.1 y.1.1) (f x.1.2 y.2.2) (f x.2.2 y.1.2)

private theorem left_test (a b c d a' c' a'' c'' : Bool)
    (h : gate a b c d = gate a' b c' d)
    (h' : gate a b c d = gate a'' b c'' d) : a = a' ∨ c = c'' := by
  revert a b c d a' c' a'' c''
  decide

private theorem right_test (a b c d b' d' b'' d'' : Bool)
    (h : gate a b c d = gate a b' c d')
    (h' : gate a b c d = gate a b'' c d'') : b = b' ∨ d = d'' := by
  revert a b c d b' d' b'' d''
  decide

private theorem both_test (a b c d a' b' c' d' : Bool)
    (h : gate a b c d = gate a' b c' d)
    (h' : gate a b c d = gate a b' c d')
    (h'' : gate a b c d = gate a' b' c' d') :
    (a = a' ∧ c = c') ∨ (b = b' ∧ d = d') := by
  revert a' b' c' d'
  cases a <;> cases b <;> cases c <;> cases d <;> decide

open scoped Classical
variable [Fintype X] [Fintype Y]

omit [Fintype Y] in
private theorem into_loose (p : X × X) (V : Finset (Y × Y)) (w : Y × Y)
    (h : ∀ v ∈ V, ∀ z ∈ V, f p.1 w.1 = f p.1 v.1 ∨ f p.2 w.2 = f p.2 z.2) :
    p ∈ loose f V := by
  by_cases he : ∀ v ∈ V, f p.1 w.1 = f p.1 v.1
  · refine mem_union_left _ (mem_product.mpr ⟨?_,mem_univ _⟩)
    refine mem_filter.mpr ⟨mem_univ _,f p.1 w.1,?_⟩
    intro y hy
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    exact (he v hv).symm
  push Not at he
  obtain ⟨v,hv,hn⟩ := he
  refine mem_union_right _ (mem_product.mpr ⟨mem_univ _,?_⟩)
  refine mem_filter.mpr ⟨mem_univ _,f p.2 w.2,?_⟩
  intro y hy
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
  exact ((h v hv z hz).resolve_left hn).symm

omit [Fintype Y] in
private theorem into_firm (p : X × X) (V : Finset (Y × Y)) (w : Y × Y)
    (h : ∀ v ∈ V, f p.1 w.1 = f p.1 v.1 ∧ f p.2 w.2 = f p.2 v.2) :
    p ∈ firm f V := by
  refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,f p.1 w.1,?_⟩,
    mem_filter.mpr ⟨mem_univ _,f p.2 w.2,?_⟩⟩
  · intro y hy
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    exact (h v hv).1.symm
  intro y hy
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
  exact (h v hv).2.symm

theorem shape (p : X × X) (q : Y × Y) {U : Finset (X × X)} {V : Finset (Y × Y)}
    (hu : U.Nonempty) (hv : V.Nonempty) (t : Bool)
    (he : ∀ u ∈ U, ∀ v ∈ V, step f (p,u) (q,v) = t) :
    p ∈ loose f V ∧ q ∈ loose (Function.swap f) U ∧
      (p ∈ firm f V ∨ q ∈ firm (Function.swap f) U) := by
  obtain ⟨u,hu⟩ := hu
  obtain ⟨v,hv⟩ := hv
  have h (x) (hx : x ∈ U) (y) (hy : y ∈ V) :=
    (he u hu v hv).trans (he x hx y hy).symm
  refine ⟨into_loose p V v ?_,into_loose q U u ?_,?_⟩
  · intro y hy z hz
    exact left_test _ _ _ _ _ _ _ _ (h u hu y hy) (h u hu z hz)
  · intro x hx z hz
    exact right_test _ _ _ _ _ _ _ _ (h x hx v hv) (h z hz v hv)
  by_cases hl : ∀ y ∈ V, f p.1 v.1 = f p.1 y.1 ∧ f p.2 v.2 = f p.2 y.2
  · exact Or.inl (into_firm p V v hl)
  refine Or.inr (into_firm q U u ?_)
  intro x hx
  by_contra hn
  apply hl
  intro y hy
  exact (both_test _ _ _ _ _ _ _ _ (h u hu y hy) (h x hx v hv) (h x hx y hy)).resolve_right hn

end LogRank.ChoiceTree
