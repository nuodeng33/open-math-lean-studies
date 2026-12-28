module

public import LogRank.SpreadSymmetry

/-! Closing the distance decrement by conditioning on the total and the diagonal. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Spread

open Finset Real
open scoped Classical
variable {A B C D I G : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype I] [Fintype G]


variable [AddCommGroup G] {p q : Law G}

theorem Stable.charge (hs : Stable p q) (m : Law A) (F : A → I) (u v : A → G) :
    512 * (R p q - bill m F u v) ≤ R (law m u) p + R (law m v) q +
      info m u + info m v - 2 * (given m (fun a => (u a,v a)) F -
        given m (fun a => u a+v a) F) := by
  have h := hs.avg (law m (diagSum F u v)) (post m (diagSum F u v) u)
    (post m (diagSum F u v) v)
  obtain ⟨h₁,h₂⟩ := diag_info m F u v
  rw [post_mix,post_mix,post_entropy,post_entropy,h₁,h₂] at h
  unfold bill info
  linarith only [h]

theorem side_bound (ht : Binary G) (w : Law G) :
    2 * (H (plus w w) - side w) ≤ 6 * R w w := by
  have hu := (self_le ht (plus w w) w).trans
    (mul_le_mul_of_nonneg_left (plus_price ht w w) (by norm_num))
  rw [R] at hu
  unfold side
  linarith only [hu]

theorem Stable.terminal (ht : Binary G) (hs : Stable p q) (w : Law G) :
    512 * (R p q - 6 * gap w w w w) ≤
      R (plus w w) p + R (plus w w) q + 6 * R w w + 2 * gap w w w w := by
  have hb := bsg ht (trial w w w w) whole firstSum across
  rw [first_side,across_side,diagonal_side ht,pair_side] at hb
  have he := hs.charge (trial w w w w) whole firstSum across
  rw [pair_side,diagonal_side ht,info,info,first_law,across_law] at he
  linarith only [hb,he,side_bound ht w]

theorem Stable.zero (ht : Binary G) (hs : Stable p q) : R p q = 0 := by
  have hh := hs.terminal ht (plus p q)
  have hl := hs.small ht
  dsimp only at hl
  exact le_antisymm (by linarith only [hh,hl,hs.self ht,triple_price ht p q]) (R_nonneg p q)

end LogRank.Spread
