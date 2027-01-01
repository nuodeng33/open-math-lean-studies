import ThinChargeParity

/-! The endpoint assumes only a finite complex matrix of odd degree
whose square is zero. The auxiliary contraction and exact size of
its complement are both constructed. -/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section
namespace ThinCharge.Packet

def Bounds (p : Packet) (u : p.X → ℤ) (l : ℤ) (n : ℕ) : Prop :=
  let q := power p n
  let v := weight p u n
  q.D * q.D = 0 ∧
  (power p (n+1)).D = p.D ⊗ₖ (1 : Matrix q.X q.X ℂ) + p.S ⊗ₖ q.D ∧
  (power p (n+1)).Dᴴ = p.Dᴴ ⊗ₖ (1 : Matrix q.X q.X ℂ) + p.S ⊗ₖ q.Dᴴ ∧
  Moves v v q.D l ∧ Moves v v q.Dᴴ (-l) ∧
  q.proj.rank ≤ (Fintype.card p.Y)^n ∧
  ∀ (I J : Type) [Fintype I] (s : I → ℤ) (F : Matrix q.X I ℂ)
    (G : Matrix J q.X ℂ),
    q.D * F = 0 → G * q.D = 0 → Moves v s F 0 →
      (G * F = G * (q.proj * F)) ∧
      (G * F).rank ≤ (q.proj * F).rank ∧
      (q.proj * F).rank ≤ (Fintype.card p.Y)^n ∧
      F.rank ≤ (q.proj * F).rank + (q.Dᴴ * F).rank ∧
      Moves v s (q.Dᴴ * F) (-l)

theorem all_powers {p : Packet} {u : p.X → ℤ} {l : ℤ} (hp : p.Good)
    (hs : Moves u u p.S 0) (hd : Moves u u p.D l) (n : ℕ) : Bounds p u l n := by
  have h := good_power hp n
  have d := (graded_power hs hd n).2
  refine ⟨h.dd, signed_step p n, signed_adjoint hp n, d, d.adj, factor_capacity p n, ?_⟩
  intro I J _ s F G hF hG e
  refine ⟨pairing h F G hF hG, ghost_rank h F G hF hG,
    (rank_mul_le_left _ F).trans (factor_capacity p n), closed_rank h F hF, ?_⟩
  simpa only [add_zero] using d.adj.mul e

theorem from_odd {X : Type} [Fintype X] [DecidableEq X]
    {D : Matrix X X ℂ} {l : ℤ} {u : X → ℤ} (dd : D * D = 0)
    (hd : Moves u u D l) (hl : Odd l) :
    ∃ (r : ℕ) (A : Matrix X (Fin r) ℂ) (B : Matrix (Fin r) X ℂ) (h : Matrix X X ℂ),
      r + 2 * D.rank = Fintype.card X ∧
      ∀ n, Bounds (model D (signOp u) h A B) u l n := by
  obtain ⟨r,A,B,h,sz,hp⟩ := automatic dd (sign_invol u) (sign_self u) (sign_odd hd hl)
  exact ⟨r, A, B, h, sz, all_powers hp (sign_moves u) hd⟩

end ThinCharge.Packet
