module

public import LogRank.BracketScale

/-! A family of exact inner approximations whose size is uniform
in the number of indices, including arbitrarily many repetitions. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Bracket

open Finset Real
open scoped Classical
open Matrix Module LogRankConjecture
variable {X Y Z E I : Type} {f : X → Y → Bool} {a b d h k m n r s t : ℕ}
open Echo
variable {W W' : Submodule ℝ (Y → ℝ)} {S P : Finset Y} {v w : Y → ℝ}


variable [Fintype Y] [Nonempty Y]

theorem universal (hr : 2 ≤ r) (hk : k ≤ s) (hp : 0 < k) (hs : s ≤ r)
    (hw : finrank ℝ W ≤ k) :
    ∃ D : Finset (Finset Y), D.card ≤ amount (64*r) s k ∧
      (∀ A ∈ D, Fintype.card Y ≤ 2*s*A.card) ∧
      ∀ v ∈ W, Fintype.card Y ≤ s*(region v).card → ∃ A ∈ D, A ⊆ region v := by
  have h (S : Finset Y) (hS : S.card ≤ probes r s k) :
      (Flips.cut S (gaps W k)).card ≤ (probes r s k + 1)^power k :=
    (gap_count hw S).trans (Nat.pow_le_pow_left (Nat.add_le_add_right hS 1) _)
  obtain ⟨T,hT,ht⟩ := Flips.net (by omega : 0 < 2*s) (gaps W k) h
    (economical hr (hk.trans hs) hp hs)
  exact complete hw ((Nat.add_le_add_right hT k).trans (room r s k))
    (fun u p => ht (u,p))

end LogRank.Bracket
