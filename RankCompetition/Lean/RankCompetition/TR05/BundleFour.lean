module

public import RankCompetition.TR05.BundleLayout
public import RankCompetition.TR05.BundleStep

/-!
Four modes satisfy the same sufficient room condition without an extra
base-case estimate. The remaining triple uses the coefficient planes.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Bundles

open RankCompetition.TR05.Group RankCompetition.TR05.Group.Block
open RankCompetition.TR05.Confluence RankCompetition.TR05.Confluence.Band

open RankCompetition.TR05.Radix.Doubles
variable {d r : ℕ} {n : Fin d → ℕ} {T : Finset (Fin d)} {c : ℕ}

theorem initial_three (hn : ∀ i, 2 ≤ n i) (ht : T.card = 3) (hr : 2 ≤ r)
    (hc : 2 ≤ c) (hi : ∀ j ∈ T, n j ≤ c) (ha : r*(c+height n T) ≤ c*size n T)
    (hm : 4 * height n T * (c+height n T) ≤ size n T) :
    ∃ q, (r+1)/2 ≤ c*q ∧ (r+1)/2*2 + q*(2*height n T-1) ≤ size n T ∧
      WorksAt n T q := by
  obtain ⟨a,b,u,he,hu,hb⟩ := last n ht
  have ha' := listed hn he (show a ∈ [a,b,u] by simp)
  have hb' := listed hn he (show b ∈ [a,b,u] by simp)
  have hu' := triple_top he hi
  have hh := triple_h hn he
  obtain ⟨q,hq,hk,hw⟩ := plan_rows (by omega : 0 < c)
    (show 0 < height n T by omega) hr ha hm
  rw [triple_size he] at hm hq
  obtain ⟨m,t,h₁,h₂,h₃,h₄,h₅,h₆⟩ := plane_round ha' hb' hu hb hu' hh hm
  have h₇ : q ≤ m*t := by
    have hv := lt_of_mul_lt_mul_left (hq.trans_le h₆) (Nat.zero_le _)
    omega
  have h₈ : t ≤ m*t := by simpa only [one_mul] using Nat.mul_le_mul_right t (show 1 ≤ m from h₁)
  have h₉ : 2*(m*t-t)+t*(a+b) ≤ a*b := by
    have hm' := Nat.mul_le_mul_right t h₂
    have h' := congrArg (t * ·) hh
    have hx : 2*(m*t-t)+2*t = 2*(m*t) := by omega
    nlinarith only [h₅,h',hm',hx]
  refine ⟨q,hk,hw,fun p => ?_⟩
  exact (from_three hn he h₁ h₂ h₃ h₄ h₈ le_rfl h₉ p).down h₇

end RankCompetition.TR05.Bundles
