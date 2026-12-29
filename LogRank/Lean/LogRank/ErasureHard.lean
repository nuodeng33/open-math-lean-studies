module

public import LogRank.ErasurePublic
public import LogRank.ErasureChanged

/-! All budgets and both orientations on one physical pair of input sets. Changes are counted in the smaller block itself. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Erasure

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Greedy
variable {z a s j : ℕ} {f : X → Y → Bool}

variable [Fintype X] [Fintype Y] {S A' : Finset X} {T B' : Finset Y}

def Obstacle (f : X → Y → Bool) (s c : ℕ) :=
  (∀ b d : ℕ, 4*b+height s*d ≤ c →
    ∀ E : Matrix X Y ℝ, s*nnz E ≤ b*(Fintype.card X*Fintype.card Y) →
      ∃ n > d, Nonempty (Cube f E n)) ∧
  (∀ b d z : ℕ, 4*b+(z+height s*d) ≤ c →
    ∀ E : Matrix X Y ℝ, s*nnz E ≤ b*(Fintype.card X*Fintype.card Y) → ¬ Menu f E d z) ∧
  (∀ b d : ℕ, 4*b+height s*(128*d) ≤ c →
    ∀ E : Matrix X Y ℝ, s*nnz E ≤ b*(Fintype.card X*Fintype.card Y) →
      ¬ RandomSign f E d (2/3) ∧ ¬ Mix f E d (2/3) ∧ ¬ Respond f E d (2/3)) ∧
  (∀ b d z j : ℕ, 4*b+(z+height s*d) ≤ c → 0 < d → 0 < j → j ≤ 2^z →
    ∀ g : X → Y → Bool, s*changes f g ≤ b*(Fintype.card X*Fintype.card Y) →
      Maximal g d j ∧ Maximal (Function.swap g) d j)

theorem Core.obstacle (hc : Core f s c S T) (hs : A' ⊆ S) (ht : B' ⊆ T)
    (hx : S.card ≤ 2^q*A'.card) (hy : T.card ≤ 2^q*B'.card) (hq : q < c) :
    Obstacle (block f A' B') s (c-q) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro b d hh E he
    rw [Fintype.card_coe,Fintype.card_coe] at he
    exact hc.force hs ht hx hy hq (by omega) E he
  · intro b d z hh E he
    rw [Fintype.card_coe,Fintype.card_coe] at he
    exact hc.no_menu hs ht hx hy hq (by omega) E he
  · intro b d hh E he
    rw [Fintype.card_coe,Fintype.card_coe] at he
    obtain ⟨n,hn,⟨C⟩⟩ := hc.force (d := 128*d) hs ht hx hy hq (by omega) E he
    have hu : ¬ Respond (block f A' B') E d (2/3) :=
      fun hw => hn.not_ge (Respond.small hw C)
    exact ⟨fun h => hu (Mix.respond h.mix),fun h => hu (Mix.respond h),hu⟩
  intro b d z j hh hd hj hz g he
  rw [Fintype.card_coe,Fintype.card_coe] at he
  exact hc.changed hs ht hx hy (by omega) hd hj hz g he

end LogRank.Erasure
