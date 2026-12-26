module

public import RankCompetition.TR05.BundleBottom

/-!
Split the remaining pairs as evenly as possible over the available
two-dimensional coefficient spaces. An odd final size may leave one
coefficient coordinate unassigned.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Bundles

open RankCompetition.TR05.Group RankCompetition.TR05.Group.Block
open RankCompetition.TR05.Confluence RankCompetition.TR05.Confluence.Band

variable {a b c k s : ℕ}

theorem bottom_slots (ha : 2 ≤ a) (hb : 2 ≤ b) (hac : a ≤ c) (hbc : b ≤ c)
    (hk : 0 < k) (hu : 12*(k-1) < a*b) :
    ∃ m t, 0 < m ∧ 2*m ≤ c ∧ 2*t ≤ a ∧ 2*t ≤ b ∧ t ≤ k ∧ k ≤ m*t ∧
      2*(k-t) + t*(a+b) ≤ a*b := by
  let m := c/2
  have hm : 0 < m ∧ 2*m ≤ c ∧ c-1 ≤ 2*m := by unfold m;omega
  obtain ⟨h₁,h₂⟩ := div_ceil k m hk hm.1
  let t := (k-1)/m+1
  have h₃ : m*(t-1) < k := by simpa only [t,Nat.add_sub_cancel] using h₁
  have hh := Nat.mul_le_mul_right (t-1) hm.2.2
  rw [mul_assoc] at hh
  have hs : (c-1)*(t-1) ≤ 2*(k-1) := by omega
  have ht : t ≤ k := by have := Nat.mul_le_mul_right (t-1) (show 1 ≤ m from hm.1);omega
  refine ⟨m,t,hm.1,hm.2.1,?_,?_,ht,h₂,bottom_cost ha hb hac hbc ht hs hu hk⟩
  · apply twice_le ha
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ b by omega)
    have he := Nat.mul_le_mul_right (t-1) (show b ≤ 2*(c-1) by omega)
    nlinarith only [he,hs,hu]
  apply twice_le hb
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ a by omega)
  have he := Nat.mul_le_mul_right (t-1) (show a ≤ 2*(c-1) by omega)
  nlinarith only [he,hs,hu]

theorem base_three {d : ℕ} {n : Fin d → ℕ} {S : Finset (Fin d)}
    (hn : ∀ i, 2 ≤ n i) (he : Search.FitsList n S [a,b,c])
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hac : a ≤ c) (hbc : b ≤ c)
    (hs : 6*c ≤ s) (hk : 0 < k) (hm : 2*s*(k-1) < a*b*c) :
    Radix.Doubles.WorksAt n S k := by
  have hu : 12*(k-1) < a*b := by
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le c)
    have := Nat.mul_le_mul_right (k-1) hs
    nlinarith only [this,hm]
  obtain ⟨m,t,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := bottom_slots ha hb hac hbc hk hu
  exact from_three hn he h₁ h₂ h₃ h₄ h₅ h₆ h₇

end RankCompetition.TR05.Bundles
