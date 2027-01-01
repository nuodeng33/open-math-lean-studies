module

public import LogRank.FrostShrink
public import LogRank.FrostWitnessBase

/-! The same linear map works for every paired input. Its output on the input itself supplies the coefficient vector. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Frost

open Finset Real
open scoped Classical
open Matrix Jet Moment Compression MatchScale
variable {d p t a e r : ℕ}

variable {H L Z Y : Type} [Fintype H] [Fintype L] [Fintype Z]
    {Q : Matrix Z (H × L) ℝ} {V : Finset Y}
variable {P : Matrix (Words H L d a) (Words H L d a) ℝ}

private theorem complete (hd : 16 ≤ d) (hQ : Contractive Q) {v : H → ℝ} {w : L → ℝ}
    {B : Matrix H L ℝ} {c : Z → ℝ} (hv : v ⬝ᵥ v = 1) (hw : w ⬝ᵥ w = 1)
    (hB : Contractive Bᵀ) (hl : B *ᵥ w = v) (hr : Bᵀ *ᵥ v = w)
    (hq : ∀ i j, B i j = (Qᵀ *ᵥ c) (i,j)) (hn : 0 < t^d) (hc : c ⬝ᵥ c ≤ ((t^d:ℕ):ℝ)^2)
    (ha : (t^d)^2 ≤ a) :
    ∃ k, Match.mass k ≤ (2*((t^d:ℕ):ℝ)^2)^((d+1)*a) ∧
      Match.mass ((detector d Q a)ᵀ *ᵥ k - Match.pure v w (length d*(d*a))) ≤ 1/2^(d*a) := by
  let E := B - vecMulVec v w
  have h : B = E + vecMulVec v w := (sub_add_cancel _ _).symm
  have he := Match.sub_pair_left hv hr
  have hf := Match.sub_pair_right hw hl
  have ht := Match.contract_sub_pair hw hl hB
  have hs : Match.mMass E ≤ ((t^d:ℕ):ℝ)^2 := by
    unfold E
    rw [Match.mMass_sub hv hw hl,Match.mMass_eq hq]
    exact (sub_le_self _ zero_le_one).trans ((Match.contract_transpose hQ c).trans hc)
  have hp : 1 ≤ ((t^d:ℕ):ℝ)^2 := one_le_pow₀ (by exact_mod_cast hn)
  have hg : (MatchScale.spread d+1)*(active d a).card ≤ length d*(d*a) := by rw [active_card hd]; exact length_le hd a
  refine ⟨Match.witness c v w E (active d a) (d*a),?_,?_⟩
  · simpa only [active_card hd] using Match.mass_witness_le hv hw hp hc hs (active d a) (d*a)
  rw [detector,Match.mass_diff hq h]
  apply (Match.remainder_mass_le hv hw h he hf ht hs (b := MatchScale.spread d) (show 0 < MatchScale.spread d by unfold MatchScale.spread; positivity) hg _).trans
  rw [active_card hd]
  exact match_error ha

theorem paired_fit (C : Frost.Witness Q d t V) (hQ : Contractive Q)
    (hR : Room d e t) (ha : (t^d)^2 ≤ a) (hp : Smooth Q d t a P) (i : V) :
    ∃ k, en (pair (mono (C.v i) (length d*(d*a))) (mono (C.w i) (length d*(d*a))) -
       Pᵀ *ᵥ k) + slack (d*a) * en k ≤ 2/2^(d*a) := by
  have ht₀ := hR.pos
  have hn : 0 < t^d := by positivity
  obtain ⟨k,hk,hu⟩ := complete (Q := Q) (B := C.B i) hR.order hQ
    (C.left i) (C.right i) (C.short_trans i) (C.apply_left i) (C.apply_right i)
    (fun a b => congrFun (C.lift i) (a,b)) hn (C.budget i) ha
  rw [← pure_eq]
  refine ⟨_, poly_fit hp ?_ hu ?_⟩
  · rw [pure_eq,en_pair,en_mono,en_mono, show en (C.v i) = 1 from C.left i,
        show en (C.w i) = 1 from C.right i,one_pow,one_mul]
  exact (mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ 1/(t:ℝ)^((2*d+4)*(d*a)))).trans
    (match_cost hR a)

end LogRank.Frost
