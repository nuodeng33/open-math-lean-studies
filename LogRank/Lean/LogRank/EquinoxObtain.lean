module

public import LogRank.EquinoxExpand

/-! Choose the common mean-normalized factors within the rank of the sign table. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Equinox

open Finset Real
open scoped Classical
open Matrix Angle Compression LogRankConjecture Volume Subtable
variable {X Y H Z J : Type} {f : X → Y → Bool}
  {U V : Finset X} {T W : Finset Y} {L A B c : ℝ} {r n k : ℕ}


theorem obtain_lists [Fintype Y] (hu : U.Nonempty) (ht : T.Nonempty)
    (hf : (commMatrix f).rank ≤ r) :
    ∃ (n : ℕ) (x : X → Fin n → ℝ) (y : Y → Fin n → ℝ),
      n ≤ r+1 ∧ Aligned f U T x y := by
  let M := Paths.signed (cut f U T)
  have hp : 0 < nuclear M := (area_pos hu ht).trans_le (area_le _)
  have hm : nuclear ((nuclear M)⁻¹ • M) = 1 := by
    rw [nuclear_scale _ (by positivity),inv_mul_cancel₀ hp.ne']
  obtain ⟨n,hn,P,Q,he,hP,hQ⟩ := nuclear_factors ((nuclear M)⁻¹ • M)
  rw [hm] at hP hQ
  have hh := nuclear_charge P Q
  rw [← he,hm,hP,one_mul,one_pow] at hh
  have hs : ((nuclear M)⁻¹ • M).rank ≤ M.rank := by
    have h₀ : (nuclear M)⁻¹ • M = ((nuclear M)⁻¹ • (1 : Matrix ↥U ↥U ℝ)) * M := by
      rw [Matrix.smul_mul,Matrix.one_mul]
    rw [h₀]
    exact rank_mul_le_right _ _
  have hm' : M.rank ≤ r + 1 :=
    (Paths.signed_rank _).trans (Nat.add_le_add_right
      ((rank_pullInputs f (Subtype.val : ↥U → X) (Subtype.val : ↥T → Y)).trans hf) 1)
  refine ⟨n,expand U P,expand T Qᵀ,hn.trans (hs.trans hm'),hu,ht,?_,?_,?_⟩
  · rw [expand_avg hu,hP]
  · rw [expand_avg ht,mass_trans]
    exact le_antisymm hQ hh
  · apply expand_pair
    rw [transpose_transpose]
    exact he

end LogRank.Equinox
