module

public import LogRank.NestedGaps

/-! Increase the rank by one while changing entries only in one corresponding row and column after reindexing. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Nested

open Finset Matrix LogRankConjecture
open scoped Classical
open Tally
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

variable {N a p u g s : ℕ}

variable {K : Kit a p} {F : Fin r ⊕ Fin m → Fin r ⊕ Fin m → Bool}

theorem shrink {v : ℕ} (e : Fin m ↪ Fin (2^a)) (i : Fin v ↪ Fin m)
    (hr : p ≤ r) (K : Kit a p) :
    block K hr (i.trans e) =
      fun x y => block K hr e (Sum.map id i x) (Sum.map id i y) := by
  funext x y
  cases x <;> cases y <;> rfl

theorem raise (e : Fin (m+1) ↪ Fin (2^a)) (i : Fin m ↪ Fin (m+1))
    (hr : p ≤ r) (K : Kit a p) :
    let g := Sum.map (Fin.castSuccEmb : Fin r ↪ Fin (r+1)) (id : Fin m → Fin m)
    ∀ x y, block K (hr.trans (Nat.le_succ r)) (i.trans e) (g x) (g y) =
      block K hr e (Sum.map id i x) (Sum.map id i y) := by
  intro g x y
  apply Bool.eq_iff_iff.mpr
  simp only [block,incidence,decide_eq_true_iff]
  have hh (L : Fin m → Set (Fin p)) (x : Fin r ⊕ Fin m) :
      labels (hr.trans (Nat.le_succ r)) L (g x) =
        extra (Nat.le_succ r) (labels hr L x) := by
    cases x with
    | inl v => exact Set.image_singleton.symm
    | inr j =>
      change (Fin.castLEEmb _) '' L j = (Fin.castLEEmb _) '' ((Fin.castLEEmb hr) '' L j)
      rw [Set.image_image]
      rfl
  rw [hh,hh]
  exact (extra_iff _ _ _).trans (by
    cases x <;> cases y <;> rfl)

theorem successor (h : Uniform K) (q : Shape a p n r (m+1))
    (e : Fin (m+1) ↪ Fin (2^a)) (i : Fin m ↪ Fin (m+1)) :
    let hr := q.low.trans (Nat.le_succ r)
    let G := block K hr (i.trans e)
    let g := Sum.map (Fin.castSuccEmb : Fin r ↪ Fin (r+1)) (id : Fin m → Fin m)
    (∀ x y, G (g x) (g y) = block K q.low e (Sum.map id i x) (Sum.map id i y)) ∧
    (commMatrix G).rank = (commMatrix (block K q.low e)).rank+1 ∧
    detCommComplexity G = n+1 ∧ detCommComplexity (block K q.low e) = n+1 := by
  intro hr G g
  have q' : Shape a p n (r+1) m :=
    ⟨q.pos,q.len,hr,by have := q.size;omega,by have := q.high;omega⟩
  have h₁ := h q e
  have h₂ := h q' (i.trans e)
  exact ⟨raise e i q.low K,h₂.rank.trans (congrArg Nat.succ h₁.rank.symm),h₂.depth,h₁.depth⟩

theorem main (ha : 2^42 ≤ a) :
    ∃ K : Kit a (ground a), Uniform K ∧
      ∀ (n r m : ℕ) (q : Shape a (ground a) n r m)
        (e : Fin m ↪ Fin (2^a)), 4*r ≤ 2^n →
          BlockLift.SwitchGap (block K q.low e) false (2^(n-(base a+1))) ∧
          ∀ k, 0 < k → k < r → BlockLift.SwitchGap (block K q.low e) true k := by
  obtain ⟨K,h⟩ := exists_uniform (a := a)
    (Nat.pow_le_pow_right (by decide) (show base a ≤ a by have := feasible ha; omega))
  exact ⟨K,h,fun _ _ _ q e hr => (competition h q e hr).2⟩

end LogRank.Nested
