module

public import LogRank.FrontierUnbalanced
public import LogRank.FrontierCoarse

/-! Select one common protocol depth before choosing the two lists of inputs. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Frontier

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Sample
variable {a j s u v N L D : ℕ}


theorem Window.small (hw : Window n k t) (hs : 4*width n < lost n k)
    (ha : a < (n+2)*k) (hm : 2^n*t ≤ a*u) (hu : u ≤ 2^n)
    (hj : 2*(j+v) ≤ 2*k+t) (hv : v ≤ k) :
    Pay n k a j ∨ Pay n k u v := by
  obtain ⟨hl,hh⟩ := hw.unbalanced hs ha hm
  have ht := hw.big
  have hq := hw.short
  have hp : 0 < k := by omega
  by_cases h : 4*max 1 v+t ≤ 4*k
  · exact Or.inr (pay_large (by nlinarith only [hh,hp]) hh hv hp (hw.long_fit hp hv h hl))
  have hi : 4 ≤ t := by have := width_lb n;unfold lost at hs;omega
  apply Or.inl
  exact hw.short_pay (side_lb hm hu) (by omega) hi

def Level (n k b : ℕ) :=
  ∀ a u j v : ℕ, a ≤ 2^n → u ≤ 2^n → 2^n*2^b ≤ a*u →
    j ≤ k → v ≤ k → 2*(j+v) ≤ 2*k+2^b → Pay n k a j ∨ Pay n k u v

theorem level (hk : base n ≤ k) (hm : 2*k ≤ 2^n) :
    ∃ b, 0 < b ∧ b ≤ n ∧ Level n k b := by
  have hp : 8 ≤ k := by
    have : 0 < (n+1)^2 := by positivity
    unfold base at hk
    omega
  by_cases hs : lost n k ≤ 4*width n
  · obtain ⟨b,hb,hu,h₁,h₂⟩ := coarse hp hm
    refine ⟨b,hb,hu,fun a u j v ha hw h _ _ hj => ?_⟩
    rcases le_total j v with hh|hh
    · exact Or.inl (coarse_pay hk hs h₁ h₂ (side_lb h hw) (by omega))
    exact Or.inr (coarse_pay hk hs h₁ h₂ (side_lb (by rw [mul_comm u];exact h) ha) (by omega))
  obtain ⟨b,hb,hu,q⟩ := window hk (by omega)
  refine ⟨b,hb,hu,fun a u j v ha hw h hx hy hj => ?_⟩
  rcases lt_or_ge a ((n+2)*k) with h₁|h₁
  · exact q.small (by omega) h₁ h hw hj hy
  rcases lt_or_ge u ((n+2)*k) with h₂|h₂
  · rw [mul_comm a] at h
    exact (q.small (j := v) (by omega) h₂ h ha (by omega) hx).symm
  exact q.large (by omega) (by omega) ha hw h hj hx hy h₁ h₂

end LogRank.Frontier
