module

public import LogRank.SpreadFibering

/-! The two fibering estimates at a minimizing pair, following Tao's symmetric reduction. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Spread

open Finset Real
open scoped Classical
variable {A B C D I G : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype I] [Fintype G]


variable [AddCommGroup G] {p q : Law G}

theorem Stable.self (ht : Binary G) (hs : Stable p q) :
    512 * R (plus p q) (plus p q) ≤ 517 * R p q := by
  have h := hs.fibers_bound p q q p
  rw [plus_comm q p,R_comm q p] at h
  have hk : (H (plus p q) - H q) + (H (plus p q) - H p) = R p q := by
    rw [R]; ring
  have hq := self_le ht q p
  rw [R_comm q p] at hq
  linarith only [h,hk,hq,self_le ht p q,gap_nn p q q p]

theorem triple_price (ht : Binary G) (p q : Law G) :
    R (plus (plus p q) (plus p q)) p + R (plus (plus p q) (plus p q)) q ≤
      6 * R (plus p q) (plus p q) + 6 * R p q := by
  let w := plus p q
  have h := plus_price ht q p
  rw [plus_comm q p,R_comm q p] at h
  have h₁ := triangle ht (plus w w) w p
  have h₂ := triangle ht (plus w w) w q
  change R (plus w w) p + R (plus w w) q ≤ _
  linarith only [h,h₁,h₂,plus_price ht p q,plus_price ht w w]

theorem Stable.small (ht : Binary G) (hs : Stable p q) :
    let w := plus p q
    1024 * gap w w w w ≤ 30 * R p q := by
  let w := plus p q
  have ha := hs.fibers_bound w w w w
  have hb := hs (plus w w) (plus w w)
  have hl : 2 * (H (plus w w) - H w) = R w w := by rw [R];ring
  have hd : R w p + R w q ≤ 6 * R p q := by
    have h := plus_price ht q p
    rw [plus_comm q p,R_comm q p] at h
    exact (add_le_add (plus_price ht p q) h).trans_eq (by ring)
  change 1024 * gap w w w w ≤ _
  have he : 512 * R w w ≤ 517 * R p q := hs.self ht
  have ht' : R (plus w w) p + R (plus w w) q ≤ 6 * R w w + 6 * R p q :=
    triple_price ht p q
  linarith only [ha,hb,hl,hd,he,ht',R_nonneg p q]

end LogRank.Spread
