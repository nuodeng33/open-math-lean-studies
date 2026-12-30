module

public import LogRank.ArcTaylorLift
public import LogRank.ArcTaylorFour

/-! Fourth-moment cost of a single order in the marked Taylor expansion. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Arc

open Finset Matrix Jet Compression
open scoped Classical
variable {Z A : Type} [Fintype Z] {d k s h n : ℕ}

theorem taylor_four [Fintype A] (r : ℝ) (C : Matrix (Key Z d) A ℝ)
    (H U : Op Z d) (f : Coef Z d) (hs : h+s = k) (hk : k+k = d) (hn : 2*n ≤ s) :
    four d (taylorTerm r C H U f s h n) ≤
      (d:ℝ)^(4*n) * four d (fun p : Tape A h × Tape (Key Z d) n =>
        poly (liftT r H (cuts U (cuts C f h p.1) n p.2) (s-2*n))) := by
  let X (p : Tape A h) (y : Tape (Key Z d) n) :=
    poly (liftT r H (cuts U (cuts C f h p) n y) (s-2*n))
  exact Taylor.coat_four X (fun _ _ => ⟨_,rfl⟩)
    (by omega : s-2*n+2*n ≤ k) hk

end LogRank.Square.Fast.Arc
