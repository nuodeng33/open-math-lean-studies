module

public import LogRank.StatePickTest
public import LogRank.CascadeSpread

/-! A challenge may choose both populations after seeing the retained rows. Any real output space can be used. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.StatePick

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real BinaryGrowth
variable {t c e : ℝ} [Fintype X] [Fintype Y] [Fintype Z]

open Abundant
variable {a p j : ℕ} {f : X → Y → Bool} {z : Matrix X Z ℝ} {S T U : Finset X}

def Trial (z : Matrix X Z ℝ) (t : ℝ) (S U : Finset X) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (H : Matrix I Z ℝ), mass H ≤ t ∧
    nuclear (H*(cloud z U)ᵀ) + 1/4 < nuclear (H*(cloud z S)ᵀ)

def Stable (z : Matrix X Z ℝ) (t : ℝ) (T : Finset X) (n : ℕ) : Prop :=
  ∀ S ⊆ T, ∀ U ⊆ T, T.card ≤ 2^n*S.card → T.card ≤ 2^n*U.card → ¬ Trial z t S U

omit [Fintype X] in
theorem choose_set (hz : ∀ x, z x ⬝ᵥ z x ≤ 1) (hs : S.Nonempty)
    (hk : 0 < k) (he : -(view z S).val ≤ (h:ℝ)+1) (n : ℕ) :
    ∃ T ⊆ S, T.Nonempty ∧ S.card ≤ 2^(128*(1+n)*k*(h+1))*T.card ∧ Stable z k T n := by
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  obtain ⟨T,hT,hu,ha,hl⟩ := pick hz (t := 64*(1+n)*(k:ℝ)) (by positivity) hs
  refine ⟨T,hT,hu,?_,?_⟩
  · have hh : log ((S.card:ℝ)/T.card) ≤ ((64*(1+n)*k*(h+1):ℕ):ℝ) := by
      push_cast
      exact hl.trans (mul_le_mul_of_nonneg_left he (by positivity))
    rw [show 128*(1+n)*k*(h+1) = 2*(64*(1+n)*k*(h+1)) by ring]
    exact from_log hs.card_pos hu.card_pos hh
  intro S' hs' U hu' h₁ h₂ h
  obtain ⟨I,_,H,hH,h'⟩ := h
  have hv := Finset.card_pos.mpr hu
  have hc := Finset.card_pos.mp (Nat.pos_of_mul_pos_left (hv.trans_le h₁))
  have hd := Finset.card_pos.mp (Nat.pos_of_mul_pos_left (hv.trans_le h₂))
  exact h'.not_ge (ha.compare hk' hs' hc h₁ hu' hd h₂ H hH)

end LogRank.StatePick
