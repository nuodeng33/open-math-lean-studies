module

public import LogRank.MotionResolve

/-! One subgroup works simultaneously on many of the original orbit indices. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Motion

open Finset Matrix Compression Moment Periods
open scoped Classical
variable {X Y Z Q : Type} {n k p q t h L d b c u m e r : ℕ}

variable {G I : Type} [AddCommGroup G] [Fintype G] [Fintype I] {χ : I → G → ℝ}
  {H K : AddSubgroup G}
variable {A R : Finset X} {T T' : Finset Q} {f : X → Q × G → Bool}
  {W U S : Finset (Q × G)}

variable {J : Type} [Fintype J] {F : G → Matrix J J ℝ} {v : Q × G → J → ℝ}

def GainOn (W : Finset (Q × G)) (T : Finset Q) (e r : ℕ) :=
  ∃ H : AddSubgroup G, ∃ T' ⊆ T, indexAt H e ∧ T.card ≤ 2^r*T'.card ∧
    ∀ a ∈ T', increases (over W a) H

theorem gather [Nonempty I] [Nonempty J] (hG : Spread.Binary G) (hχ : Signs χ)
    (hw : Bundle W T b) (ht : T.Nonempty)
    (hh : Detector J f A W S F v) (hu : U ⊆ S) (hs : S ⊆ W)
    (hm : W.card ≤ 2^m * U.card)
    (hv : ∀ u ∈ U, active f A W F v u)
    (hl : Fintype.card J ≤ 2^d) (hb : b ≤ n) (hr : b+m+1 ≤ r)
    (hn : 4096 * 2^r * Fintype.card J ≤ 2^(2*2^k))
    (hp : 4096 * 2^r * 2^n ≤ 2^(2*2^k)) :
    GainOn W T (bits n k) (r + choices d n k) := by
  obtain ⟨V,hV,hV₁,hV₂⟩ := hw.keep_part (hu.trans hs) hm
  obtain ⟨D,hD,hD'⟩ := common_list hG hχ hh.short hh.symm hh.pos hl hn hp
  have he (a) (ha : a ∈ V) : ∃ K ∈ D, indexAt K (bits n k) ∧ increases (over W a) K := by
    have ha' := hw.fiber (hV ha)
    have hj := hV₂.big a ha
    rw [part_over _ ha] at hj
    have hk : (over U a).Nonempty := card_pos.mp
      (Nat.pos_of_mul_pos_left (Fintype.card_pos.trans_le hj))
    exact hD' (over W a) (over U a) (fun y => v (a,y)) ha'
      ((hw.big _ (hV ha)).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hb)))
      hk (hj.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hr)))
      (fun y hy => hh.unit _ (hu (over_mem.mp hy))) (fun y hy => (hv _ (over_mem.mp hy)).2)
      (pointwise hh hu hv a ha' hk)
  obtain ⟨K,_,R,hR,h₁,h₂⟩ := pigeon (nonempty_of_mass ht hV₁) hD he
  obtain ⟨a,ha⟩ := nonempty_of_mass (nonempty_of_mass ht hV₁) h₁
  have h₃ := hV₁.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hr))
  exact ⟨K,R,hR.trans hV,(h₂ a ha).1,combine h₃ h₁,fun _ hi => (h₂ _ hi).2⟩

end LogRank.Motion
