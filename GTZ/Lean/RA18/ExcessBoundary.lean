module

public import StructureCompetition.StableCore.CoreEquivalence

public import RA18.ExcessBall
public import RA18.ExcessIntrinsic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-! A genuinely local robust and stable competition theorem, using the original successful row choices. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight.Excess
open Matrix Finset Filter Topology Universal
open StructureCompetition
open scoped Classical Matrix.Norms.Elementwise
variable {ι : Type} [Fintype ι] {r : ℕ}
    {A : Matrix ι (Fin r) ℝ} {w : ι → ℝ}


def NearCompetition (A : Matrix ι (Fin r) ℝ) (w : ι → ℝ) : Prop :=
  ∀ V ∈ 𝓝 (A,w), ∃ b > (0:ℝ), ∃ c < (∑ i, w i),
    let K := cutBall A w b c
    K ⊆ V ∩ Domain ι r (∑ i, w i) ∧ IsCompact K ∧ (interior K).Nonempty ∧
      misses (interior K) (Fintype.card ι) ∧
      ∀ j, 1 ≤ j → j ≤ Fintype.card ι → Advantage (∑ i, w i) K j

theorem competition (ha : Function.Injective A.mulVec) (hw : ∀ i, 0 < w i)
    (hz : Zone r w) (ho : Obstructed A w) (hb : below (∑ i, w i) ι r) :
    NearCompetition A w := by
  intro V hV
  obtain ⟨b,hb',c,hc,hs,hm⟩ := misses_anywhere ha hw hz ho hV
  have hn : (interior (cutBall A w b c)).Nonempty := by
    obtain ⟨x,hx,_⟩ := hm ∅ (by simp)
    exact ⟨x,hx⟩
  refine ⟨b,hb',c,hc,hs,cutBall_compact _ _ _ _,hn,hm,?_⟩
  intro j hj hj'
  refine intrinsic hb (cutBall_compact _ _ _ _) (hn.mono interior_subset)
    (hs.trans Set.inter_subset_right) ?_ hj
  intro T ht
  obtain ⟨d,hd,hf⟩ := hm T (ht.trans hj')
  exact ⟨d,interior_subset hd,hf⟩

theorem at_minimum (hm : Minimum A w) (hz : Zone r w) :
    Fintype.card ι < (tightSets A w).card ∧ NearCompetition A w :=
  ⟨minimum_zone hm hz,competition hm.full hm.pos hz hm.lost (below_minimum hm)⟩

theorem endpoint (hm : Minimum A w) (hr : 2 ≤ r) (hn : r+1 < Fintype.card ι)
    (ht : ∑ i, w i ≤ 1) :
    Fintype.card ι < (tightSets A w).card ∧ NearCompetition A w :=
  at_minimum hm (Zone.endpoint hm.pos hr hn ht)

end RA18.Weight.Excess
