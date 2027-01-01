import ThinChargeReturn

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section
namespace ThinCharge.Packet

theorem from_lef {X : Type} [Fintype X] [DecidableEq X]
    {D L a b : Matrix X X ℂ} {u : X → ℤ} {l d : ℤ}
    (hard : Lef u d L) (hd : Moves u u D l) (hl : Odd l) (nz : D ≠ 0)
    (cd : Commute D L) (ha : Moves u u a 0) (hb : Moves u u b 0)
    (ab : a*b = 1) (ba : b*a = 1)
    (back : Commute (b*(a*(D*D)*b)ᴴ*a) L) :
    0 < l ∧ D * D = 0 ∧
    ∃ (r : ℕ) (A : Matrix X (Fin r) ℂ) (B : Matrix (Fin r) X ℂ) (h : Matrix X X ℂ),
      r + 2 * D.rank = Fintype.card X ∧
      ∀ n, Bounds (model D (signOp u) h A B) u l n := by
  have hn : 0 ≤ l := le_of_not_gt (fun e => nz (no_negative hard hd e cd))
  have pos : 0 < l := by obtain ⟨z,hz⟩ := hl; omega
  have dd := adjoint_test hard (hd.mul hd) (by omega) ha hb ab ba back
  exact ⟨pos,dd,from_odd dd hd hl⟩

end ThinCharge.Packet
