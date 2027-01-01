module

public import LogRank.EquinoxTied

/-! Balanced second moments, all conditional energy bounds and explicit area loss from rank alone. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Equinox

open Finset Real
open scoped Classical
open Matrix Angle Compression LogRankConjecture Volume Subtable
variable {X Y H Z J : Type} {f : X → Y → Bool}
  {U V : Finset X} {T W : Finset Y} {L A B c : ℝ} {r n k : ℕ}


theorem ranked [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (hl : 0 < L) (hf : (commMatrix f).rank ≤ r) :
    ∃ (U : Finset X) (T : Finset Y) (d : ℕ) (x : X → Fin d → ℝ) (y : Y → Fin d → ℝ),
      Tied f L U T x y ∧ d ≤ r+1 ∧ 1 ≤ norm f U T ∧ norm f U T ≤ √((r:ℝ)+1) ∧
      Canopy.loss U T ≤ L * (log ((r:ℝ)+1) / 2 - log (norm f U T)) := by
  obtain ⟨U,T,hp⟩ := peak f hl
  obtain ⟨d,x,y,hd,h⟩ := obtain_lists hp.row hp.col hf
  exact ⟨U,T,d,x,y,tie hp h,hd,norm_ge _ hp.row hp.col,
    norm_bound hf hp.row hp.col,hp.loss hf⟩

end LogRank.Equinox
