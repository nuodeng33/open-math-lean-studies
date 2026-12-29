module

public import LogRank.SubtableCount

/-! A sampled leaf extends on both alphabets simultaneously. Combining siblings needs one additional communication bit. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Subtable

open Finset Matrix LogRankConjecture Relay
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

variable {f : X → Y → Bool} {l : Fin m → X} {e : Fin m → Y}
    {S T : Finset (Fin m)} {a : Bool}

variable [Fintype X] [Fintype Y]

def Extends (f : X → Y → Bool) (l : Fin m → X) (e : Fin m → Y)
    (S T : Finset (Fin m)) (d c : ℕ) : Prop :=
  ∃ p ∈ pool f m d c, ∃ q ∈ pool (Function.swap f) m d c,
    (∀ i ∈ S, l i ∈ p l) ∧ (∀ j ∈ T, e j ∈ q e) ∧ Relay.Patch f (p l) (q e) c

theorem Extends.swap (hs : Extends f l e S T d c) :
    Extends (Function.swap f) e l T S d c := by
  obtain ⟨p,hp,q,hq,h₁,h₂,h⟩ := hs
  exact ⟨q,hq,p,hp,h₂,h₁,Polar.transpose h⟩

theorem constant (hr : (commMatrix f).rank+1 ≤ d)
    (hm : ∀ i ∈ S, ∀ j ∈ T, f (l i) (e j) = a) (c : ℕ) :
    Extends f l e S T d c := by
  have ht : (commMatrix (Function.swap f)).rank+1 ≤ d := by
    change (bitMatrix (Function.swap f)).rank+1 ≤ d
    rw [swap_rank]
    exact hr
  obtain ⟨s,hs⟩ := determined hr a l S
  obtain ⟨t,hk⟩ := determined ht a e T
  refine ⟨leaf f (a,s),pad_reader ?_ c,leaf (Function.swap f) (a,t),pad_reader ?_ c,?_⟩
  · rw [pool]
    exact mem_image_of_mem _ (mem_univ _)
  · rw [pool]
    exact mem_image_of_mem _ (mem_univ _)
  simp only [leaf,hs,hk]
  exact ⟨fun _ hi => covers _ _ _ hi,fun _ hi => covers _ _ _ hi,.leaf a,Nat.zero_le _,
    fun _ hx _ hy => (applied hm hx hy).symm⟩

theorem combine (g : Fin m → Bool)
    (h : ∀ b : Bool, Extends f l e S (T.filter fun i => g i=b) d c) :
    Extends f l e S T d (c+1) := by
  obtain ⟨p,hp,q,hq,h₁,h₂,H⟩ := h false
  obtain ⟨p',hp',q',hq',h₃,h₄,K⟩ := h true
  refine ⟨_,joined false hp hp',_,joined true hq hq',?_,?_,?_⟩
  · exact fun i hi => mem_inter.mpr ⟨h₁ i hi,h₃ i hi⟩
  · intro j hj
    cases he : g j with
    | false => exact mem_union_left _ (h₂ j (mem_filter.mpr ⟨hj,he⟩))
    | true => exact mem_union_right _ (h₄ j (mem_filter.mpr ⟨hj,he⟩))
  exact Polar.glue H K

end LogRank.Subtable
