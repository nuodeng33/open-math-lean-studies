module

public import LogRank.TunedBase
public import LogRank.TunedTrace

/-! Pick both integer exponents at the same time and keep the smaller alphabet threshold separate from the rank reserve. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Tuned

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Jet Rounds Compression
variable {s j a z N l p v : ℕ} {f : X → Y → Bool}
set_option exponentiation.threshold 10000

open Real Blend

variable {J x M : ℝ}

theorem room (hk : 1 ≤ k) (hv : 0 < v)
    (h₁ : log ((2:ℝ)^(64*(2*(2*k)+4))) ≤ log ((v:ℝ)^k))
    (h₂ : log ((2:ℝ)^(2*k) * (threshold k:ℝ)^k) ≤ log ((v:ℝ)^k)) :
    Room (2*k) k v (v^k) := by
  have hp : 0 < (threshold k:ℝ) := by unfold threshold;positivity
  have ha : 2^(2*k)*threshold k^k ≤ v^k := by
    exact_mod_cast (log_le_log_iff (by positivity) (by positivity)).mp h₂
  refine ⟨hk,?_,rfl,?_,ha⟩
  · exact (Nat.pow_le_pow_iff_left (by omega : k ≠ 0)).mp
      ((Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)).trans ha)
  exact_mod_cast (log_le_log_iff (by positivity) (by positivity)).mp h₁

theorem choose (hJ : 1 ≤ J) (hx : 12000 ≤ J/scale J) :
    ∃ k v b : ℕ, Room (2*k) k v b ∧ J ≤ (2*k:ℕ)*log (b:ℝ) ∧
      60*log (b:ℝ) ≤ 241*scale J := by
  let x := J/scale J
  let k := ⌊x/8⌋₊+1
  obtain ⟨h₀,he,hw⟩ := identity hJ
  have hu := (window hJ hx hw).1
  have hm : 9*x ≤ scale J := (show 9*x ≤ x*weight J by change 0 < x at h₀;nlinarith).trans_eq he
  have hM : 0 < scale J := by change 0 < x at h₀;linarith
  have hk : 1 ≤ k := Nat.succ_pos _
  have hl : (k:ℝ) ≤ x/8+1 := by
    rw [show k=⌊x/8⌋₊+1 from rfl,Nat.cast_add,Nat.cast_one]
    exact add_le_add (Nat.floor_le (by unfold x;positivity)) le_rfl
  obtain ⟨h₁,h₂⟩ := Tuned.reserve hx hm hl
  obtain ⟨v,hv,hv',hv''⟩ := Tuned.round hM hk h₂
  have h₃ := active hJ hx hw hl
  rw [he] at h₃
  refine ⟨k,v,v^k,Tuned.room hk hv (h₁.trans hv') (h₃.trans hv'),?_,by rwa [Nat.cast_pow]⟩
  have hk' : x/8 < (k:ℝ) := by simpa [k] using Nat.lt_floor_add_one (x/8)
  have hu' : J ≤ 2*(k:ℝ)*(4*scale J) := by
    have hm' := (div_le_iff₀ hM).mp (show J/scale J ≤ 8*k by change x ≤ _;linarith)
    linarith only [hm']
  push_cast
  exact hu'.trans (mul_le_mul_of_nonneg_left hv' (by positivity))

end LogRank.Tuned
