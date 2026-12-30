module

public import LogRank.MatchScaleWitness

/-! The number of required hits is a fraction d/(d+1) of all marked positions. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.MatchScale

open Finset Real
open scoped Classical
open Matrix Jet Moment Compression
variable {d p t a e r : ℕ}

variable {H L I Z Y : Type} [Fintype H] [Fintype L] [Fintype I] [Fintype Z]
    {Q : Matrix Z (H × L) ℝ} {S : Matrix L I ℝ} {A : Y → Matrix H I ℝ}
    {U V : Finset Y}

def active (d a : ℕ) : Finset (Fin (length d*(d*a))) :=
  if h : (d+1)*a ≤ length d*(d*a) then
    (univ : Finset (Fin ((d+1)*a))).map (Fin.castLEEmb h)
  else ∅

theorem active_card (hd : 16 ≤ d) (a : ℕ) : (active d a).card = (d+1)*a := by
  have h : (d+1)*a ≤ length d*(d*a) :=
    (Nat.le_mul_of_pos_left _ (by positivity)).trans (length_le hd a)
  simp [active,h]

def detector (d : ℕ) (Q : Matrix Z (H × L) ℝ) (a : ℕ) :
    Matrix (Match.Output H L Z (length d*(d*a))) (Match.Words H L (length d*(d*a))) ℝ :=
  Match.detector Q (active d a) (d*a)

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
  have hg : (spread d+1)*(active d a).card ≤ length d*(d*a) := by rw [active_card hd]; exact length_le hd a
  refine ⟨Match.witness c v w E (active d a) (d*a),?_,?_⟩
  · simpa only [active_card hd] using Match.mass_witness_le hv hw hp hc hs (active d a) (d*a)
  rw [detector,Match.mass_diff hq h]
  apply (Match.remainder_mass_le hv hw h he hf ht hs (b := spread d) (show 0 < spread d by unfold spread; positivity) hg _).trans
  rw [active_card hd]
  exact match_error ha

theorem crossing_fit (C : Witness Q d t V) (hQ : Contractive Q)
    (hR : Room d e t) (hn : 0 < t^d) (ha : (t^d)^2 ≤ a) (i : V) :
    ∃ k, en (pair (mono (C.v i) (length d*(d*a))) (mono (C.w i) (length d*(d*a))) -
       (detector d Q a)ᵀ *ᵥ k) + (1/(t:ℝ)^((2*d+4)*(d*a))) * en k ≤ 2/2^(d*a) := by
  have ht₀ := hR.pos
  obtain ⟨k,hk,hu⟩ := complete (Q := Q) (B := C.B i) hR.order hQ
    (C.left i) (C.right i) (C.short_trans i) (C.apply_left i) (C.apply_right i)
    (fun a b => congrFun (C.lift i) (a,b)) hn (C.budget i) ha
  refine ⟨k,?_⟩
  rw [ordered_en,← pure_eq]
  apply le_trans (add_le_add hu
    ((mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ 1/(t:ℝ)^((2*d+4)*(d*a)))).trans
    (match_cost hR a)))
  rw [← add_div,one_add_one_eq_two]

end LogRank.MatchScale
