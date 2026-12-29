module

public import LogRank.AxisDecoder

/-! A polynomial number of coordinates suffices even when the rank increase is much larger than the logarithm of the original rank. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Axis

open Finset Matrix Module Switchboard LogRankConjecture
open scoped Classical
variable {X Y Z A B I J : Type} {s q a b c d h k m n r p : ℕ}

open BlockLift
variable [Fintype X] [Fintype A] [Fintype B] {f : X → X → Bool}
  {M : A → B → Bool} {l : Input s q X → A} {e : Query s q X → B}

theorem resistant (hf : StableFamily m p f) (x₀ : X) (hq : 2*fan a ≤ q)
    (hs : s*q*target a ≤ 2^p) (hz : 2^b * Fintype.card X ≤ 2^s) :
    Rigid m p a b (bundle s q f) := by
  intro U V I _ _ _ G l e T ht he hr
  let g := fun u => G (l u)
  have hh : Includes f g e := he
  obtain ⟨R,hR⟩ := hh.split x₀ ((rank_pullInputs G l id).trans hr)
  obtain ⟨E,hE,hu⟩ := hR.uniform hq ht e
  refine ⟨E,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos_iff.mpr (show Nonempty X from ⟨x₀⟩))
    rw [← mul_assoc,mul_comm (Fintype.card X)]
    exact (Nat.mul_le_mul_right _ hz).trans hE
  intro i hi
  apply Costly.of_panels
  intro v d k hk hp
  obtain ⟨H,hrank,hp'⟩ := panels hh hR (hu i hi) (hp.pull l id)
  have hm : s*q ≤ 2^p := (Nat.le_mul_of_pos_right _ (by unfold target; positivity)).trans hs
  exact ((hf.changed H (hrank.trans hs)).panels v _ k hk hp').trans (Nat.mul_le_mul_right _ hm)

theorem share [Fintype I] {T : I → B → B}
    (ht : Common T) (h : Rigid m p a b (bundle s q f))
    (he : ∀ u v, M (l u) (e v) = bundle s q f u v)
    (hr : (commMatrix M).rank ≤ (commMatrix (bundle s q f)).rank + a) :
    ∃ E : Finset I, 2^b * E.card ≤ Fintype.card I ∧
      ∀ i ∉ E, m*m/2 ≤ p+detCommComplexity (Translates.change (T i) M) := by
  obtain ⟨E,hE,hh⟩ := h M l e T ht he hr
  exact ⟨E,hE,fun i hi => (hh i hi).lower⟩

end LogRank.Axis
