module

public import LogRank.CondenseChoice

/-! The children have a rank budget determined by their parent's remaining depth. A leaf can stop early. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Condense

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

def combine (side : Bool) (K L : Box X Y) : Box X Y :=
  if side then (K.1 ∪ L.1,K.2 ∩ L.2) else (K.1 ∩ L.1,K.2 ∪ L.2)

def fork (z : Bool × Rule X Y m × Rule X Y m × Rule X Y m) : Rule X Y m :=
  fun w K =>
    let Q := z.2.1 w K
    combine z.1 (z.2.2.1 w Q) (z.2.2.2 w Q)

def pool (f : X → Y → Bool) (m : ℕ) : ℕ → ℕ → Finset (Rule X Y m)
  | 0,d => choices f m d
  | c+1,d =>
    let Q := choices f m d
    let L := pool f m c (2^(c+1))
    Q ∪ ((univ : Finset Bool) ×ˢ (Q ×ˢ (L ×ˢ L))).image fork

variable {f : X → Y → Bool} {w : Word X Y m} {K : Box X Y}
  {S T : Finset (Fin m)} {p : Rule X Y m}

theorem ticket (hp : p ∈ choices f m d) : p ∈ pool f m c d := by
  cases c with
  | zero => exact hp
  | succ c => rw [pool];exact mem_union_left _ hp

theorem joined (side : Bool) {p₁ p₂ : Rule X Y m} (hp : p ∈ choices f m d)
    (h₁ : p₁ ∈ pool f m c (2^(c+1))) (h₂ : p₂ ∈ pool f m c (2^(c+1))) :
    fork (side,p,p₁,p₂) ∈ pool f m (c+1) d := by
  rw [pool]
  exact mem_union_right _ (mem_image_of_mem _ (mem_product.mpr
    ⟨mem_univ _,mem_product.mpr ⟨hp,mem_product.mpr ⟨h₁,h₂⟩⟩⟩))

def Works (f : X → Y → Bool) (w : Word X Y m) (K : Box X Y)
    (S T : Finset (Fin m)) (c d : ℕ) : Prop :=
  ∃ p ∈ pool f m c d, Contains w S T (p w K) ∧ Relay.Patch f (p w K).1 (p w K).2 c

theorem constant (h : Contains w S T K) (hr : (commMatrix (portion f K)).rank ≤ d)
    {a : Bool} (hh : ∀ i ∈ S, ∀ j ∈ T, sample f w i j = a) :
    Works f w K S T c d := by
  obtain ⟨p,hp,hu,he⟩ := trim h hr (!a)
  have hz : colorMatrix (Subtable.cut (sample f w) S T) (!a) = 0 := by
    ext i j
    simp [Subtable.cut,hh i i.property j j.property]
  rw [hz,rank_zero] at he
  let N := colorMatrix (portion f (p w K)) (!a)
  have hh' : N.rank = 0 := Nat.eq_zero_of_le_zero he
  rw [← finrank_span_range_col,Submodule.finrank_eq_zero] at hh'
  have ht : N = 0 := by
    ext x y
    have hc : N.col y ∈ Submodule.span ℝ (Set.range N.col) :=
      Submodule.subset_span (Set.mem_range_self _)
    rw [hh',Submodule.mem_bot] at hc
    exact congrFun hc x
  refine ⟨p,ticket hp,hu,.leaf a,Nat.zero_le _,fun x hx y hy => ?_⟩
  have hh' : (if f x y = !a then (1:ℝ) else 0) = 0 :=
    congrFun (congrFun ht ⟨x,hx⟩) ⟨y,hy⟩
  change a = f x y
  cases a <;> cases h' : f x y <;> simp [h'] at hh' ⊢

end LogRank.Condense
