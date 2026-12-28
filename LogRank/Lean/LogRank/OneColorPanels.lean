module

public import LogRank.AffineBarrier

/-! A cover of the cells of just one color, by rectangles that
can contain both colors. Control the rank on each rectangle. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Panels

open Finset LogRankConjecture
variable {X Y I Z : Type} {f : X → Y → Bool} {b : Bool}
  {m n d k r h s t : ℕ}

def Panel (f : X → Y → Bool) (A : Set X) (B : Set Y) (k : ℕ) :=
  ∀ (U V : Type) [Fintype U] [Fintype V] (u : U → X) (v : V → Y),
    (∀ i, u i ∈ A) → (∀ j, v j ∈ B) →
      (bitMatrix (fun i j => f (u i) (v j))).rank ≤ k

def Family (f : X → Y → Bool) (b : Bool) (m k : ℕ) :=
  ∃ (A : Fin m → Set X) (B : Fin m → Set Y),
    (∀ x y, f x y = b → ∃ i, x ∈ A i ∧ y ∈ B i) ∧
    ∀ i, Panel f (A i) (B i) k

theorem Family.pull {U V : Type} (p : Family f b m k) (u : U → X) (v : V → Y) :
    Family (fun i j => f (u i) (v j)) b m k := by
  obtain ⟨A,B,hg,ht⟩ := p
  exact ⟨fun i => u ⁻¹' A i,fun i => v ⁻¹' B i,fun i j => hg _ _,
    fun i L R _ _ u' v' => ht i L R (u ∘ u') (v ∘ v')⟩

theorem Family.swap (p : Family f b m k) : Family (Function.swap f) b m k := by
  obtain ⟨A,B,hg,ht⟩ := p
  refine ⟨B,A,fun y x h => ?_,fun i L R _ _ u v hu hv => ?_⟩
  · obtain ⟨i,hx,hy⟩ := hg x y h
    exact ⟨i,hy,hx⟩
  exact (swap_rank _).trans_le (ht i R L v u hv hu)

theorem of_cover (hc : Covers f b m) : Family f b m b.toNat := by
  obtain ⟨A,B,h⟩ := hc
  exact ⟨A,B,fun x y => (h x y).mp,fun i _ _ _ _ u v hu hv =>
    bit_block_rank u v fun x y => (h _ _).mpr ⟨i,hu x,hv y⟩⟩

def Switches (f : X → Y → Bool) (b : Bool) (m s : ℕ) :=
  ∃ (A : Fin m → Finset X) (B : Fin m → Finset Y),
    (∀ i, Thin f s (A i)) ∧ (∀ i, Thin (Function.swap f) s (B i)) ∧
    ∀ x y, f x y = b → (∃ i, x ∈ A i) ∨ ∃ i, y ∈ B i

theorem Family.split [Fintype X] [Fintype Y] (p : Family f b m k) :
    Switches f b m (((bitMatrix f).rank+k)/2) := by
  classical
  obtain ⟨A,B,hg,ht⟩ := p
  let s := ((bitMatrix f).rank+k)/2
  let U := fun i => (A i).toFinset
  let V := fun i => (B i).toFinset
  have hs i : Thin f s (U i) ∨ Thin (Function.swap f) s (V i) := by
    refine thin_of_rank_block (U i) (V i) (ht i _ _ _ _ ?_ ?_)
    · exact fun z => Set.mem_toFinset.mp z.property
    exact fun z => Set.mem_toFinset.mp z.property
  have hz {X Y : Type} (g : X → Y → Bool) : Thin g s ∅ := by
    exact (Matrix.rank_le_card_height _).trans (by simp)
  refine ⟨fun i => if Thin f s (U i) then U i else ∅,
    fun i => if Thin (Function.swap f) s (V i) then V i else ∅,
    fun i => ?_,fun i => ?_,fun x y h => ?_⟩
  · dsimp only
    split <;> first | assumption | exact hz _
  · dsimp only
    split <;> first | assumption | exact hz _
  obtain ⟨i,hx,hy⟩ := hg _ _ h
  rcases hs i with hl|hr
  · exact Or.inl ⟨i,by simp [hl,U,hx]⟩
  exact Or.inr ⟨i,by simp [hr,V,hy]⟩

end LogRank.Panels
