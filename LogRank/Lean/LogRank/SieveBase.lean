module

public import LogRank.LensLeft
public import LogRank.FrostSupport
public import LogRank.JetRankRules

/-! A family of row directions is specified by a bounded synthesis map. The direction inside the family may be selected after the detector. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Sieve

open Finset Real
open scoped Classical
open Matrix Jet Moment Compression
variable {d t a e r : ℕ}
variable {H L I J Z Y : Type} [Fintype H] [Fintype L] [Fintype I] [Fintype J] [Fintype Z]
  {A : Y → Matrix H I ℝ} {F : Y → Matrix H J ℝ}
  {Q : Matrix Z (H × L) ℝ} {S : Matrix L I ℝ}
  {U V T : Finset Y}



def Covered (F : Matrix H J ℝ) (t a : ℕ) (v : H → ℝ) : Prop :=
  v ⬝ᵥ v = 1 ∧ ∃ z : J → ℝ, z ⬝ᵥ z ≤ (t:ℝ)^(2*a) ∧ F *ᵥ z = v

def Escape (F : Matrix H J ℝ) (B : Matrix H L ℝ) (t d a : ℕ) : Prop :=
  ∀ v : H → ℝ, Covered F t a v →
    √(test Bᵀ v) ≤ ((t^d:ℕ):ℝ)⁻¹ ∨ ¬opLE B (2*√(test Bᵀ v))

def safe (U : Finset Y) (F : Y → Matrix H J ℝ) (A : Y → Matrix H I ℝ)
    (S : Matrix L I ℝ) (t d a : ℕ) :=
  U.filter fun i => Escape (F i) (A i * Sᵀ) t d a

def colRank (F : Y → Matrix H J ℝ) : ℕ :=
  listRank (fun p : Y × J => (F p.1).col p.2)

theorem Covered.rank {v : V → H → ℝ} (h : ∀ i : V, Covered (F i) t a (v i)) :
    listRank v ≤ colRank F := by
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  obtain ⟨z,_,he⟩ := (h i).2
  have hx : v i = ∑ j, z j • (F i).col j := by
    rw [← he]
    ext l
    simp [mulVec,dotProduct,mul_comm]
  rw [hx]
  apply Submodule.sum_mem
  intro j _
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i,j),rfl⟩)

theorem Covered.test_le {M : Matrix H J ℝ} {v : H → ℝ}
    (h : Covered M t a v) (Q : Matrix Z (H × L) ℝ) (w : L → ℝ) :
    test Q (tens v w) ≤ (t:ℝ)^(2*a) * probe Q M w := by
  obtain ⟨z,hz,rfl⟩ := h.2
  rw [section_test,probe_mass, test, mulVec_mulVec, mul_comm]
  have hm := Compression.times_en (sectionAt Q w * M) z
  simp only [en] at hm
  exact hm.trans (mul_le_mul_of_nonneg_left hz (LogRank.Angle.mass_nn _))

end LogRank.Sieve
