module

public import LogRank.SharpCrossWitness

/-! Use twenty-four possible matches for each sixteen required ones,
leaving the tensor length in the dyadic descent unchanged. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Jet.SharpCross

open Finset Matrix Moment Compression Real

variable {H L I Z Y : Type} [Fintype H] [Fintype L] [Fintype I] [Fintype Z]
    {Q : Matrix Z (H × L) ℝ} {S : Matrix L I ℝ} {A : Y → Matrix H I ℝ}
    {U V : Finset Y} {n a r e : ℕ} {t : ℝ}

def active (a : ℕ) : Finset (Fin (256*(16*a))) :=
  (univ : Finset (Fin (24*a))).map (Fin.castLEEmb (by omega))

theorem active_card (a : ℕ) : (active a).card = 24*a := by simp [active]

def detector (Q : Matrix Z (H × L) ℝ) (a : ℕ) :
    Matrix (Match.Output H L Z (256*(16*a))) (Match.Words H L (256*(16*a))) ℝ :=
  Match.detector Q (active a) (16*a)

private theorem complete (hQ : Contractive Q) {v : H → ℝ} {w : L → ℝ}
    {B : Matrix H L ℝ} {c : Z → ℝ} (hv : v ⬝ᵥ v = 1) (hw : w ⬝ᵥ w = 1)
    (hB : Contractive Bᵀ) (hl : B *ᵥ w = v) (hr : Bᵀ *ᵥ v = w)
    (hq : ∀ i j, B i j = (Qᵀ *ᵥ c) (i,j)) (hn : 0 < n) (hc : c ⬝ᵥ c ≤ (n:ℝ)^2)
    (ha : n^2 ≤ a) :
    ∃ k, Match.mass k ≤ (2*(n:ℝ)^2)^(24*a) ∧
      Match.mass ((detector Q a)ᵀ *ᵥ k - Match.pure v w (256*(16*a))) ≤ 1/2^(16*a) := by
  let E := B - vecMulVec v w
  have h : B = E + vecMulVec v w := (sub_add_cancel _ _).symm
  have he := Match.sub_pair_left hv hr
  have hf := Match.sub_pair_right hw hl
  have ht := Match.contract_sub_pair hw hl hB
  have hs : Match.mMass E ≤ (n:ℝ)^2 := by
    unfold E
    rw [Match.mMass_sub hv hw hl,Match.mMass_eq hq]
    exact (sub_le_self _ zero_le_one).trans ((Match.contract_transpose hQ c).trans hc)
  have hp : 1 ≤ (n:ℝ)^2 := one_le_pow₀ (by exact_mod_cast hn)
  have hg : (169+1)*(active a).card ≤ 256*(16*a) := by rw [active_card]; omega
  refine ⟨Match.witness c v w E (active a) (16*a),?_,?_⟩
  · simpa only [active_card] using Match.mass_witness_le hv hw hp hc hs (active a) (16*a)
  rw [detector,Match.mass_diff hq h]
  apply (Match.remainder_mass_le hv hw h he hf ht hs (b := 169) (by decide) hg _).trans
  rw [active_card,Nat.cast_ofNat]
  exact match_error ha

theorem crossing_fit (C : Witness Q n t V) (hQ : Contractive Q)
    (ht : 16 ≤ t) (he : (n:ℝ) = t^64) (hn : 0 < n) (ha : n^2 ≤ a) (i : V) :
    ∃ k, en (pair (mono (C.v i) (256*(16*a))) (mono (C.w i) (256*(16*a))) -
       (detector Q a)ᵀ *ᵥ k) + (1/t^(194*(16*a))) * en k ≤ 2/2^(16*a) := by
  have ht₀ : 0 < t := by linarith only [ht]
  obtain ⟨k,hk,hu⟩ := complete (Q := Q) (B := C.B i) hQ
    (C.left i) (C.right i) (C.short_trans i) (C.apply_left i) (C.apply_right i)
    (fun a b => congrFun (C.lift i) (a,b)) hn (C.budget i) ha
  refine ⟨k,?_⟩
  rw [ordered_en,← pure_eq]
  apply le_trans (add_le_add hu
    ((mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ 1/t^(194*(16*a)))).trans
    (match_cost ht he a)))
  rw [← add_div,one_add_one_eq_two]

end LogRank.Jet.SharpCross
