module

public import LogRank.LiftInvScale
public import LogRank.LiftInvLate
public import LogRank.LiftPick

/-! A linear obstruction to shortening the projected inverse measurement window. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.NilTest

open Finset Jet Matrix Square Compression

variable {I : Type} [Fintype I] [DecidableEq I] {b d s k : ℕ} {C : ℝ}

theorem Packed.inverse_gap [Nonempty I] (P : Packed I b d s)
    (hkd : k + k = d) (h : 4 * (s - 1) < d) (hC : 0 < C) :
    ∃ ξ τ a : ℝ, 0 < ξ ∧ ξ < 1 ∧ 0 < τ ∧ τ ≤ 1 ∧ 0 < a ∧
    ∃ p v : Key (Key I b) d → ℝ,
      (∀ U : Finset I, Jet.eval (lifted I b ξ τ U) ⬝ᵥ p = a * ∏ i : I, nodes I τ U i) ∧
      InverseGap (lifted I b ξ τ) ∅ s C (ξ ^ d) p v := by
  have hU : 1 ≤ en (P.image 0) + 1 := le_add_of_nonneg_left (en_nn _)
  let B := Fast.radix d ^ (60 * d)
  obtain ⟨ξ, a, hξ, hξ', ha, hnorm, hprice⟩ :=
    inverse_scales P.slots h hU (LiftMoment.key_size (Key I b) d)
      (hC.trans_le (le_max_left C B))
  have he : 0 < ξ ^ d := pow_pos hξ _
  obtain ⟨τ, ht, ht', _, hi, hw⟩ :=
    P.pick hξ.ne' a he (c := fun _ => 0) continuous_const rfl
  let z := lifted I b ξ τ
  let p := raw ξ⁻¹ a (P.image τ)
  have hn : ∀ U : Finset I, Jet.eval (z U) ⬝ᵥ p = a * ∏ i : I, nodes I τ U i :=
    P.at_node hξ.ne' a τ
  obtain ⟨v, hv, hc, hr, hpair⟩ :=
    lift_moment (I := I) (b := b) (D := d) hξ hξ'.le ht ht'
  have hp : en p ≤ 1 :=
    (raw_bound (one_le_inv₀ hξ |>.mpr hξ'.le) a (P.deg τ)).trans
      ((mul_le_mul_of_nonneg_left hi (sq_nonneg _)).trans hnorm)
  have hs : DegreeLE p s := raw_degree (P.deg τ) _ _
  have hz : p (empty _ _) = 0 := raw_zero (P.zero τ) _ _
  have hg : max C B * ξ ^ d < |p ⬝ᵥ v| ^ 4 := by
    rw [hpair p hn]
    exact hprice
  have hw' : ∀ t ≤ s, ∀ H : Op (Key I b) d, Moment.Contractive H →
      (∀ i, H.col i ∈ positive z ∅) → en (Square.read H (concat p p) t) < (ξ ^ d) ^ 2 := by
    intro t ht H hH hpos
    simpa only [quad, zero_smul, add_zero] using hw t ht H hH hpos
  have hshort : ∀ t ≤ s, ∀ H : Op (Key I b) d, Moment.Contractive H →
      en (Square.read (Jet.F z ∅ * H) (concat p p) t) < (ξ ^ d) ^ 2 := by
    intro t ht H hH
    apply hw' t ht _ (projected_short (F_contractive z ∅) hH)
    apply F_identity
    rw [← Matrix.mul_assoc, F_idem]
  have hcap := P.length
  have hlate := late_read z ∅ (by omega : 1 ≤ d) hkd (by omega : s ≤ k) hp hv hc hz hs he hr
    ((mul_le_mul_of_nonneg_right (le_max_right C B) he.le).trans_lt hg) hshort
  exact ⟨ξ, τ, a, hξ, hξ', ht, ht', ha, p, v, hn,
    ⟨he, pow_le_one₀ hξ.le hξ'.le, hp, hv, hc, hz, hs, hr,
      (mul_le_mul_of_nonneg_right (le_max_left C B) he.le).trans_lt hg, hw', hshort, hlate⟩⟩

theorem linear_inverse_obstruction (hs : 1 ≤ s) (h : 2 * s ≤ k + 1) (hC : 0 < C) :
    let I := Fin (2 ^ (s - 1))
    let b := 2 ^ s
    ∃ ξ τ a : ℝ, 0 < ξ ∧ ξ < 1 ∧ 0 < τ ∧ τ ≤ 1 ∧ 0 < a ∧
    ∃ p v : Key (Key I b) (2 * k) → ℝ,
      (∀ U : Finset I, Jet.eval (lifted I b ξ τ U) ⬝ᵥ p = a * ∏ i : I, nodes I τ U i) ∧
      InverseGap (lifted I b ξ τ) ∅ s C (ξ ^ (2 * k)) p v := by
  let I := Fin (2 ^ (s - 1))
  have hi : Fintype.card I = 2 ^ (s - 1) := Fintype.card_fin _
  let _ : Nonempty I := ⟨⟨0, Nat.two_pow_pos _⟩⟩
  have hb : Fintype.card I + Fintype.card I ≤ 2 ^ s := by
    rw [hi, ← Nat.mul_two, ← pow_succ, Nat.sub_add_cancel hs]
  obtain ⟨P⟩ := packed_exists hs (by omega : s + s ≤ 2 * k) hi hb
  exact P.inverse_gap (k := k) (by omega) (by omega) hC

end LogRank.NilTest
