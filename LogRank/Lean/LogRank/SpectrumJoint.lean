module

public import LogRank.SpectrumInteractive

/-! One rectangle carries the interactive, geometric and spectral obstructions simultaneously, with all permissible budgets. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Spectrum

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Volume Angle Real Erasure
variable {s j a z : ℕ} {B' L δ : ℝ} {f : X → Y → Bool}

variable [Fintype X] [Fintype Y]

def Tests (f : X → Y → Bool) (s c : ℕ) :=
  Obstacle f s c ∧ Costly f s c ∧ Barrier f s c ∧
    ∀ (L a B : ℝ) (g : X → Y → Bool),
      1 ≤ 2*L → ⌊Volume.charge s L⌋₊+2 ≤ c →
      (↑(s+1:ℕ):ℝ)*changes f g ≤ a^2*(Fintype.card X*Fintype.card Y) →
      0 ≤ B → 8*B*height (s+1)+2*|a| ≤ L → Plenty (Paths.signed g) (s+1) (B/2)

theorem tests {S A' : Finset X} {T D : Finset Y} (hc : Core f s c S T)
    (hs : A' ⊆ S) (ht : D ⊆ T)
    (hx : S.card ≤ 2^q*A'.card) (hy : T.card ≤ 2^q*D.card) (hq : q < c) :
    Tests (block f A' D) s (c-q) := by
  have hb : Barrier (block f A' D) s (c-q) := barrier hc hs ht hx hy
  exact ⟨hc.obstacle hs ht hx hy hq,costly hc hs ht hx hy hq,hb,
    fun _ _ _ _ h₀ h₁ he ha hl => Barrier.changed hb h₀ h₁ he ha hl⟩

theorem joint (hr : (commMatrix f).rank ≤ r)
    (hd : Erasure.cost r c < detCommComplexity f) :
    ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (l : I ↪ X) (e : J ↪ Y)
      (s : ℕ) (S : Finset I) (T : Finset J),
      let g := fun i j => f (l i) (e j)
      c+1 < s ∧ s ≤ r ∧ (commMatrix g).rank ≤ s ∧ S.Nonempty ∧ T.Nonempty ∧
      ∀ A ⊆ S, ∀ B ⊆ T, ∀ q < c, S.card ≤ 2^q*A.card → T.card ≤ 2^q*B.card →
        Tests (block g A B) s (c-q) ∧ Tests (block (Function.swap g) B A) s (c-q) := by
  obtain ⟨I,J,_,_,l,e,s,S,T,hs,hc⟩ := Erasure.core hr hd
  refine ⟨I,J,‹_›,‹_›,l,e,s,S,T,hc.high,hs,hc.rank,hc.left.nonempty,hc.right.nonempty,?_⟩
  intro A ha B hb q hq hx hy
  exact ⟨tests hc ha hb hx hy hq,tests hc.swap hb ha hy hx hq⟩

end LogRank.Spectrum
