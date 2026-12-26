module

public import RankCompetition.TR05.BandSlope

/-!
Propagate through any choice of complementary sizes between b
and c by increasing one coordinate at a time.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Confluence.Band

open RankCompetition.TR05.Group RankCompetition.TR05.Group.Chart
variable {K Q : Type}

open RankCompetition.TR05.Group.Block
namespace Envelope

variable {c h M b t d : ℕ} {S : Finset (Fin d)} {n a : Fin d → ℕ}

theorem fill (hb : 1 ≤ b) (hl : ∀ i, b ≤ n i) (hu : ∀ i, n i ≤ c)
    (hs : S.card ≤ t) (e : Pack c b h (b^t)) :
    Pack c b (h + ∑ i ∈ S, (n i-b)) (size n S * b^(t-S.card)) := by
  unfold size
  induction S using Finset.induction with
  | empty => simpa using e
  | @insert i S hi ih =>
    rw [card_insert_of_notMem hi] at hs ⊢
    rw [prod_insert hi,sum_insert hi,add_comm (n i-b),← add_assoc]
    refine (ih (by omega)).next hb (by have := hl i; have := hu i;omega) ?_
    rw [Nat.add_sub_of_le (hl i),
      show b^(t-S.card) = b^(t-(S.card+1))*b by
        rw [← pow_succ]; congr 1;omega]
    ring

theorem flat (hb : 1 ≤ b) (hc : b ≤ c) (hl : ∀ i, b ≤ n i)
    (hu : ∀ i, n i ≤ c)
    (e : Pack c b (S.card*(b-1)) (b^S.card)) :
    Enough c (height n S) (size n S) := by
  have hp := (fill hb hl hu (le_refl S.card) e).enough (hb.trans hc)
  have he : height n S = S.card*(b-1) + ∑ i ∈ S, (n i-b) := by
    calc
      _ = ∑ i ∈ S, (b-1+(n i-b)) := sum_congr rfl fun i _ => by have := hl i; omega
      _ = _ := by simp [sum_add_distrib]
  simpa [he] using hp

end Envelope

end RankCompetition.TR05.Confluence.Band
