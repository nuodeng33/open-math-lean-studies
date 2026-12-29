module

public import RankCompetition.TR05.JetTriangleBand

/-!
Partition the longer finite checks without duplicating any row assignments.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
namespace RankCompetition.TR05.Jet.Triangle

variable {a b c h r q s x y u v m t z w k : ℕ}
def Strip (q l u : ℕ) :=
  ∀ a b c x y s, Sizes a b c q (top a b c) x y s → l ≤ x → x<u → y ≤ endY q x →
    Choice a b c (top a b c)

theorem strip {lo n : ℕ} {ws : Tape}
    (h : sweep lo (stage q) n ws = some []) : Strip q lo (lo+n) := by
  intro a b c x y s D hx hx' hy
  obtain ⟨ws₂,d₂,h₂⟩ := swept h hx hx'
  have hxy := D.xy
  obtain ⟨ws₃,d₃,h₃⟩ := swept (f:=band q x) (lo:=x+1) (n:=endY q x-x) h₂
    (show x+1≤y by omega) (by omega)
  unfold band at h₃
  rw [← D.first,← D.second] at h₃
  obtain ⟨hl,hu⟩ := D.limits
  obtain ⟨ws₄,d₄,h₄⟩ := swept h₃ hl (by omega)
  exact D.card_ok h₄

theorem Strip.join {l d n : ℕ} (h : Strip q l d) (g : Strip q d n) : Strip q l n := by
  intro a b c x y s D h₀ h₁ h₂
  exact (lt_or_ge x d).elim (fun hu => h _ _ _ _ _ _ D h₀ hu h₂)
    (fun he => g _ _ _ _ _ _ D he h₁ h₂)

theorem Strip.cover (h : Strip q 0 (endX q+1)) : Covered q (q+1) := by
  intro u hu hv
  rw [show u=q by omega]
  intro a b c x y s D h₁ h₂
  exact h _ _ _ _ _ _ D (by omega) (by omega) h₂

end RankCompetition.TR05.Jet.Triangle
