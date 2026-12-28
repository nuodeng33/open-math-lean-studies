module

public import LogRank.TogetherTests

/-! Failure would force large paired differences on a single
fiber. The color can be fixed before the testing function,
the direction, or the mixing probability is chosen. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Corners

open Finset Real Saddle Paths
variable {X Y I : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {F : Matrix X Y ℝ} {f : X → Y → Bool} {b : Bool} {T : Potential X Y}
    {z : ℝ} {m n k h d : ℕ} {x x' : X} {y y' : Y}

open scoped Classical

variable {r : ℕ} {L : Set (Vec r)} {p p' q q' : Vec r}

variable {S : Potential X Y}

def Far (f : X → Y → Bool) (b : Bool) (T : Potential X Y) (z : ℝ) (k : ℕ) :=
  (∃ y, ∃ A : Finset X, k < A.card ∧ (∀ x ∈ A, f x y = b) ∧
    ∀ i ∈ A, ∀ j ∈ A, i ≠ j → z/4 < rowGap T z i j y) ∨
  (∃ x, ∃ B : Finset Y, k < B.card ∧ (∀ y ∈ B, f x y = b) ∧
    ∀ i ∈ B, ∀ j ∈ B, i ≠ j → z/4 < colGap T z x i j)

omit [Fintype X] [Fintype Y] in
theorem far_iff : Far f b T z k ↔ ¬Sparse f b T z k := by
  constructor
  · rintro (⟨y,A,hk,ha,he⟩|⟨x,B,hk,hb,he⟩) hs
    · exact hk.not_ge (hs.rows y A ha (fun i hi j hj hn => (he i hi j hj hn).not_ge))
    exact hk.not_ge (hs.cols x B hb (fun i hi j hj hn => (he i hi j hj hn).not_ge))
  intro hn
  by_contra hh
  apply hn
  constructor
  · intro y A ha he
    by_contra! hk
    exact hh (.inl ⟨y,A,hk,ha,fun i hi j hj ht => lt_of_not_ge (he i hi j hj ht)⟩)
  intro x B hb he
  by_contra! hk
  exact hh (.inr ⟨x,B,hk,hb,fun i hi j hj ht => lt_of_not_ge (he i hi j hj ht)⟩)

def Obstruction (A p : ℕ) :=
  ∃ (X Y : Type) (_ : Fintype X) (_ : Fintype Y) (_ : DecidableEq X) (_ : DecidableEq Y)
    (f : X → Y → Bool) (b : Bool), let r := (bitMatrix f).rank
    let k := 2^(A*height r^p)
    (∀ z T, Test f b z T → Far f b T z k) ∧
      (∃ T, Ready f T (64*scale r) ∧ Invariant (bitMatrix f) T ∧
        ∀ z, 0 < z → z ≤ step r → Far f b T z k)

theorem obstruction_iff : ¬Claim ↔ ∀ A p, Obstruction A p := by
  rw [claim_iff_uniform]
  constructor
  · intro h A p
    by_contra hn
    apply h
    refine ⟨A,p,fun X Y _ _ _ _ f b => ?_⟩
    by_contra hu
    push Not at hu
    have hv z T ht := far_iff.mpr (hu z T ht)
    obtain ⟨T,ht,hi⟩ := ready f
    exact hn ⟨X,Y,_,_,_,_,f,b,hv,T,ht,hi,fun z hz hs => hv z T (ht.test b z hz hs)⟩
  rintro h ⟨A,p,hp⟩
  obtain ⟨X,Y,_,_,_,_,f,b,hh,_⟩ := h A p
  obtain ⟨z,T,ht,hs⟩ := hp _ _ f b
  exact (far_iff.mp (hh z T ht)) hs

end LogRank.Corners
