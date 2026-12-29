module

public import LogRank.NestedLoads

/-! One finite family indexed by length, rank and arbitrary ordered sublist. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Nested

open Finset Matrix LogRankConjecture
open scoped Classical
open Tally
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

variable {N a p u g s : ℕ}

/-- A pair of lists of set labels on a p-element ground set. Extending
to rank r appends singleton rows and columns, changing no old entry. -/
structure Kit (a p : ℕ) where
  L : Fin (2^a) → Set (Fin p)
  B : Fin (2^a) → Set (Fin p)

def block (K : Kit a p) (hr : p ≤ r) (e : Fin m ↪ Fin (2^a)) :=
  incidence (labels hr (K.L ∘ e)) (labels hr (K.B ∘ e))

theorem persists (K : Kit a p) (hr : p ≤ r) (e : Fin m ↪ Fin (2^a)) (x y : Fin m) :
    block K hr e (.inr x) (.inr y) = incidence K.L K.B (e x) (e y) := by
  apply Bool.eq_iff_iff.mpr
  simp only [block,incidence,decide_eq_true_iff]
  exact extra_iff _ _ _

structure Certified (F : Fin r ⊕ Fin m → Fin r ⊕ Fin m → Bool) (n d : ℕ) : Prop where
  depth : detCommComplexity F = n+1
  rank : (commMatrix F).rank = r
  width : PolygonXC.Width (bitMatrix F) r
  partition : ∃ L R, Unique (r := r) F L R
  cover : ∀ k, Covers F true k ↔ r ≤ k
  identity : ∀ i j, F (.inl i) (.inl j) = decide (i=j)
  rows : Function.Injective F
  cols : Function.Injective (Function.swap F)
  zeros : Bounded F false m d
  ones : Bounded F true r 1

def Uniform (K : Kit a p) : Prop :=
  ∀ {n r m : ℕ} (q : Shape a p n r m) (e : Fin m ↪ Fin (2^a)),
    Certified (block K q.low e) n (limit p a)

variable [Fintype Z] {P : Source Z p a} {w : Fin (2^a) → Z}

def kitOf (P : Source Z p a) (w : Fin (2^a) → Z) : Kit a p :=
  ⟨P.L ∘ w,P.B ∘ w⟩

theorem identify (P : Source Z p a) (w : Fin (2^a) → Z)
    (hr : p ≤ r) (e : Fin m ↪ Fin (2^a)) :
    block (kitOf P w) hr e = sample P hr (w ∘ e) := by
  funext i j
  cases i <;> cases j <;> rfl

theorem Good.uniform (h : Good P w) : Uniform (kitOf P w) := by
  intro n r m q e
  rw [identify]
  have hg := unambiguous P q.low (w ∘ e)
  obtain ⟨hr,hl,hb⟩ := h.exact_rank q.low e
  refine ⟨h.full q e,hr,hg.width,⟨_,_,hg⟩,?_,singles P q.low,hl,hb,h.zeros q.low e,
    ones P q.low _⟩
  intro k
  exact ⟨diag_bound (u := Sum.inl) (v := Sum.inl) (singles P q.low),hg.cover.mono⟩

end LogRank.Nested
