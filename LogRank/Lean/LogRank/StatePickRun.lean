module

public import LogRank.StatePickBudget

/-! Pass from the retained cells directly to deterministic communication without a shattering count. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.StatePick

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real BinaryGrowth
variable {t c e : ℝ} [Fintype X] [Fintype Y] [Fintype Z]

open Jet Rounds Compression Grade Blend Tuned
variable {s j a u N l p v C : ℕ} {f : X → Y → Bool}
set_option exponentiation.threshold 10000

variable {A : ℝ}

theorem run [Nonempty Y] (h : Room p k v b)
    (hr : (Paths.signed f).rank ≤ b^p) (ha : 0 ≤ A) (he : A ≤ (b:ℝ)^k)
    (hf : Price (Paths.signed f) A) (hx : a ≤ 2^(b^3)) :
    Ready f (8*b^2210) (2*a) := by
  have hk := h.pos
  have hv := h.scale
  have hb := h.power
  have h₂ : 2 ≤ b := le_trans (by decide) h.support.big
  have hd := budget_length hk hv hb
  rw [← length_eq] at hd
  obtain ⟨d,z,hz⟩ := initial_state h hr ha he hf
  obtain ⟨V,inst,u,z',U,hC,_,hu,hW,_,hen,hrep⟩ :=
    iterate_split hk hv hb h.support hr le_rfl hd hz
  rw [Nat.zero_add] at hen
  exact ready h.support.big (by omega : lastLength k k ≤ b)
    h.enough (budget_count hk hv hb) hC
    (active_fitted h₂ hu hW (fun x => (hen x).trans (allowance_final hb h₂))
      (fun x y hy => (hrep x y hy).represents)) hx

theorem pay (hb : 32 ≤ b) (hr : r ≤ 2^(b^3)) :
    Cascade.price r (8*b^2210+3) 0 ≤ b^2215 := by
  have h₁ := small_rank hb hr
  have h₂ : height r+1 ≤ b^4 := by omega
  have h₃ : 8*b^2210+3+4+height r ≤ 10*b^2210 := by
    have := mono_exp hb (by decide : 4 ≤ 2210)
    have := high hb 2210 (by decide)
    omega
  have ht := Nat.mul_le_mul h₂ h₃
  rw [mul_left_comm,← pow_add,show 4+2210=2214 by decide] at ht
  have hh : 32*b^2214 ≤ b^2215 := (Nat.mul_le_mul_right _ hb).trans_eq
    (pow_succ' b 2214).symm
  have := high hb 2214 (by decide)
  unfold Cascade.price
  rw [pow_zero]
  omega

theorem compute (h : Room p k v b) (hr : (commMatrix f).rank+1 ≤ b^p)
    (ha : 0 ≤ A) (he : A ≤ (b:ℝ)^k) (hf : Price (Paths.signed f) A) :
    Computes f (b^2215) := by
  let r := (commMatrix f).rank
  have hb := h.support.big
  have hp : p ≤ b := by have := h.support.two;omega
  have hx : r+1 ≤ 2^(b^3) := width_to_cap (by omega) hp hr
  refine (computes_min _).weaken ((protocol (r := r) (a := r+1) (j := 0) (p := b^2210)
    le_rfl (by omega) (by rw [pow_zero,mul_one];omega) ?_).trans (pay hb (by omega)))
  intro I J _ _ _ _ l e
  refine Or.inl (run h ?_ ha he (hf.pull l e) hx)
  exact (Paths.signed_rank _).trans ((Nat.add_le_add_right (rank_pullInputs f l e) _).trans hr)

end LogRank.StatePick
