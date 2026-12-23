module

public import StructureCompetition.Physical45.Extraction

/-! NIL-PHYSICAL-44. The full basis with U = τX, including the four prescribed ordinary directions. -/
@[expose] public section
namespace StructureCompetition.Physical45
open Polynomial IsolatedGaps
open scoped Polynomial
noncomputable section

variable {a b c τ : ℝ} {p q t : ℝ[X]} {j : ℕ}

lemma row_block (t : ℝ[X]) (i k : ℕ) (hk : k < 4) :
    row t (4*i+k) = t^i*X^k := by
  rw [row,show (4*i+k)/4 = i by omega,show (4*i+k)%4 = k by omega]

lemma entry_block (a b c : ℝ) (i k d : ℕ) (hk : k < 4) (h : 4*i+k < 45) :
    entry a b c d ((quartic a b c)^i * X^k) = if d = 4*i+k then 1 else 0 := by
  rw [←row_block _ _ _ hk,entry_row _ _ _ _ h]

def scaled (t : ℝ[X]) (τ : ℝ) (j : ℕ) : ℝ[X] := t^(j/4)*(C τ*X)^(j%4)

lemma scaled_eq (t : ℝ[X]) (τ : ℝ) (j : ℕ) :
    scaled t τ j = (τ^(j%4)) • row t j := by
  simp only [scaled,row,mul_pow,smul_eq_C_mul,map_pow]
  ring

lemma scaled_expansion (a b c : ℝ) (hτ : τ ≠ 0) (hp : p.natDegree < 45) :
    ∑ j : Fin 45, (entry a b c j p / τ^(j.val%4)) • scaled (quartic a b c) τ j = p := by
  suffices ∀ j : Fin 45, (entry a b c j p / τ^(j.val%4)) • scaled (quartic a b c) τ j =
      extract a b c p j • row (quartic a b c) j by
    exact (Finset.sum_congr rfl (fun i _ => this i)).trans (rebuild_extract a b c hp)
  intro i
  rw [scaled_eq,smul_smul,div_mul_cancel₀ _ (pow_ne_zero _ hτ),entry_fin]

lemma active_inverts (a b c : ℝ) (hτ : τ ≠ 0) (i d : Fin 39) :
    active a b c τ (scaled (quartic a b c) τ (slot d)) i =
      if i = d then 1 else 0 := by
  have hd := slot_bounds d
  rw [active,scaled_eq,map_smul,entry_row _ _ _ _ (by omega),smul_eq_mul]
  by_cases he : i = d
  · subst d
    simp [hτ]
  simp [he,show slot i ≠ slot d from fun eq => he (slot_injective eq)]

lemma four_actual (a b c τ : ℝ) (i : Fin 4) :
    scaled (quartic a b c) τ (4*i.val+3) =
      τ^3 • (X^3*(quartic a b c)^i.val) ∧
    ∃ j : Fin 39, slot j = 4*i.val+3 := by
  refine ⟨?_,(slot_iff _).mpr (by omega)⟩
  rw [scaled_eq,row_block _ _ _ (by decide),mul_comm ((quartic a b c)^i.val),show (4*i.val+3)%4=3 by omega]

end
end StructureCompetition.Physical45
