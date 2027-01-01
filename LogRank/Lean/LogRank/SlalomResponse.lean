module

public import LogRank.SlalomRoom

/-! Compute the two list ranks before extending the left input to a tensor power. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Slalom

open Finset Matrix Jet Moment Compression
open scoped Classical

variable {H L I X : Type} [Fintype H] [Fintype L] [Fintype I]
    {r s : ℕ}

theorem rank_words (v : X → H → ℝ) (k : ℕ) :
    listRank (fun i => mono (v i) k) ≤ listRank v ^ k := by
  obtain ⟨D,u,hu⟩ := listRank_factor v
  have h := listRank_generated (matrixPower D k) (fun i => mono (u i) k)
  simpa only [matrixPower_apply, ← hu, Fintype.card_fun, Fintype.card_fin] using h

theorem rank_response (A : X → Matrix H L ℝ) (v : X → H → ℝ) :
    listRank (fun i => (A i)ᵀ *ᵥ v i) ≤
      listRank v * listRank (fun i => flat (A i)) := by
  classical
  let Q : Matrix (H × L) (H × L) ℝ := 1
  let x i := tens (v i) (flat (A i))
  have he (i : X) : rightShape Q *ᵥ x i = (A i)ᵀ *ᵥ v i := by
    apply rightShape_read (c := flat (A i))
    simp [Q]
  have ht := listRank_mulVec (rightShape Q) x
  simp only [he] at ht
  exact ht.trans (listRank_tens v (fun i => flat (A i)))

theorem ranks (A : X → Matrix H I ℝ) (v : X → H → ℝ) (S : Matrix L I ℝ)
    (c : X → ℝ) (k : ℕ)
    (ha : listRank (fun i => flat (A i)) ≤ s) (hv : listRank v ≤ r) :
    listRank (fun i => mono (v i) k) ≤ r^k ∧
    listRank (fun i => c i • ((A i * Sᵀ)ᵀ *ᵥ v i)) ≤ r*s :=
  ⟨(rank_words v k).trans (Nat.pow_le_pow_left hv _),
    (listRank_smul c _).trans ((rank_response (fun i => A i * Sᵀ) v).trans
      (Nat.mul_le_mul hv ((listRank_post A S).trans ha)))⟩

end LogRank.Slalom
