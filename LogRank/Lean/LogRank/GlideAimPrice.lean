module

public import LogRank.GlideAimSections

/-! Price posterior right directions by a list, a common row space, or the original test. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.GlideAim

open Finset Real Matrix Jet Moment
open scoped Classical
variable {d a E f r t u k : ℕ}

open Sieve (Covered colRank charge cutScale)

variable {H L I J Z Y : Type} [Fintype H] [Fintype L] [Fintype I] [Fintype J] [Fintype Z]
    {F : Y → Matrix H J ℝ} {G : Y → Matrix H I ℝ} {B : Y → Matrix H L ℝ}
    {Q : Matrix Z (H × L) ℝ} {U V T : Finset Y}

/-- Only labels in the selected population enter either rank. -/
def Right (Q : Matrix Z (H × L) ℝ) (B : Y → Matrix H L ℝ) (U : Finset Y)
    (r d t m : ℕ) : Prop :=
  r * listRank (fun i : U => flat (B i)) ≤ m ∨
  colRank (fun i : U => (B i)ᵀ) ≤ m ∨
  2 * Angle.mass Q * ((t^d:ℕ):ℝ)^2 ≤ (m:ℝ)

theorem response_rank {v : V → H → ℝ} {m : ℕ}
    (hv : listRank v ≤ r) (hs : V ⊆ U)
    (hR : Right Q B U r d t m) :
    listRank (fun i : V => response (B i) (v i)) ≤ m ∨
      2 * Angle.mass Q * ((t^d:ℕ):ℝ)^2 ≤ (m:ℝ) := by
  rcases hR with hl|hc|hq
  · left
    have hle : listRank (fun i : V => flat (B i)) ≤ listRank (fun i : U => flat (B i)) := by
      apply Submodule.finrank_mono
      apply Submodule.span_mono
      rintro _ ⟨i,rfl⟩
      exact ⟨⟨i,hs i.property⟩,rfl⟩
    exact (listRank_smul (fun i : V => (Aim.level (B i) (v i))⁻¹) _).trans
      ((Slalom.rank_response (fun i : V => B i) v).trans ((Nat.mul_le_mul hv hle).trans hl))
  · left
    apply le_trans _ hc
    apply Submodule.finrank_mono
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    apply Submodule.smul_mem
    have hx : (B i)ᵀ *ᵥ v i = ∑ j, v i j • (B i)ᵀ.col j := by
      ext l
      simp [mulVec,dotProduct,mul_comm]
    rw [hx]
    apply Submodule.sum_mem
    intro j _
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(⟨i,hs i.property⟩,j),rfl⟩)
  exact Or.inr hq

theorem Right.of_dim {m : ℕ} (h : Fintype.card L ≤ m) : Right Q B U r d t m :=
  Or.inr (Or.inl ((list_le_card _).trans h))

theorem Right.of_list {m : ℕ} (h : r * listRank (fun i => flat (B i)) ≤ m) :
    Right Q B U r d t m :=
  Or.inl ((Nat.mul_le_mul_left _ (Aim.restrict_rank (fun i => flat (B i)) U)).trans h)

end LogRank.GlideAim
