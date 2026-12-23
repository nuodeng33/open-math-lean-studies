module

public import StructureCompetition.IsolatedGaps.Detection
public import StructureCompetition.IsolatedGaps.DualSixPlus
public import StructureCompetition.IsolatedGaps.DualSixMinus
public import StructureCompetition.IsolatedGaps.DualSevenPlus
public import StructureCompetition.IsolatedGaps.DualSevenMinus

/-! Exact arithmetic certificates identify four real seeds, with no conditioning on the location parameter. -/
@[expose] public section
namespace StructureCompetition.IsolatedGaps
open PencilSelection Polynomial Submodule Module
open scoped Polynomial
noncomputable section

theorem all_certified (l : Level) (σ : Side) (hl : l ≠ .eight) : Certified l σ := by
  cases l <;> cases σ
  · exact certificate_six_plus
  · exact certificate_six_minus
  · exact certificate_seven_plus
  · exact certificate_seven_minus
  all_goals contradiction

variable (l : Level) (σ : Side)

lemma real_H : realizeTerms (listH l σ) = (witnessPrefix l σ).H := by
  rw [Prefix.H,witness_u,witness_w]
  have h₅ : (witnessPrefix l σ).h5 = 1 := rfl
  have h₄ : (witnessPrefix l σ).h4 = 0 := rfl
  have h₂ : (witnessPrefix l σ).h2 = 0 := rfl
  have h₁ : (witnessPrefix l σ).h1 = 0 := rfl
  simp only [listH,realizeTerms,Int.cast_one,Int.cast_add,h₅,h₄,h₂,h₁,C_0,C_1]
  ring

lemma real_L : realizeTerms (listL l σ) = (witnessPrefix l σ).L := by
  rw [Prefix.L,quartic,witness_d]
  have he : (witnessPrefix l σ).e = -1 := rfl
  simp only [listL,realizeTerms,Int.cast_one,Int.cast_neg,he,C_1]
  ring

lemma real_T : realizeTerms (listT l σ) = (witnessPrefix l σ).T := by
  rw [listT,product_real,real_H,real_L,Prefix.T]

def seedD (l : Level) (σ : Side) :=
  (witnessPrefix l σ).T + (1+X+C 2*X^2+X^4+(witnessPrefix l σ).H)

def seedB (l : Level) (σ : Side) : ℝ[X] :=
  C (parG l σ:ℝ)*X^(l.degree-5) + X^11 + X^8 + X^2 + X

def seedQ (l : Level) (σ : Side) := header l 1 1 + seedB l σ

theorem real_D : realizeTerms (listD l σ) = seedD l σ := by
  rw [listD,terms_append,terms_append,real_T,real_H,seedD]
  simp only [realizeTerms,Int.cast_one,Int.cast_ofNat,C_1]
  ring

theorem real_Q : realizeTerms (listQ l σ) = seedQ l σ := by
  simp only [listQ,realizeTerms,Int.cast_one,C_1,seedQ,header,seedB]
  ring

lemma seedD_mem :
    seedD l σ - (witnessPrefix l σ).T ∈ (witnessPrefix l σ).U := by
  rw [seedD,add_sub_cancel_left]
  refine (Prefix.U _).add_mem (early_le_U _ ?_) (H_mem _)
  exact early.add_mem (early.add_mem (early.add_mem early_one early_X)
    (mul_C_mem _ early_X2)) early_X4

theorem seedD_block : MonicBlock 3 (seedD l σ) := by
  have hp := (witnessPrefix l σ).head_aligned (seedD_mem l σ)
  have h := add_block (witnessPrefix l σ).topBlock hp (by decide)
  rwa [add_sub_cancel] at h

end

end StructureCompetition.IsolatedGaps
