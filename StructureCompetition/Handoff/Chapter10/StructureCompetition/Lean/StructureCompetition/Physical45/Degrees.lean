module

public import StructureCompetition.IsolatedGaps.Coordinates

/-! NIL-PHYSICAL-44. The 45 ordinary degrees and the 39 active degrees, including both ends. -/
@[expose] public section
namespace StructureCompetition.Physical45
open Polynomial IsolatedGaps
open scoped Polynomial
noncomputable section

abbrev Ambient := Fin 45 → ℝ
abbrev Active := Fin 39 → ℝ
abbrev Cubic := Fin 10 → ℝ

def slot (i : Fin 39) : ℕ := if i.val = 0 then 3 else i.val+4

lemma slot_bounds (i : Fin 39) : 3 ≤ slot i ∧ slot i ≤ 42 ∧ slot i ≠ 4 := by
  unfold slot
  split <;> omega

lemma slot_injective : Function.Injective slot := by
  intro i j he
  apply Fin.ext
  unfold slot at he
  split at he <;> split at he <;> omega

lemma slot_iff (j : ℕ) : (∃ i, slot i = j) ↔ 3 ≤ j ∧ j ≤ 42 ∧ j ≠ 4 := by
  constructor
  · rintro ⟨i,rfl⟩;exact slot_bounds _
  rintro ⟨h,k,n⟩
  by_cases eq : j = 3
  · exact ⟨0,by subst j;rfl⟩
  exact ⟨⟨j-4,by omega⟩,by simp only [slot];split <;> omega⟩

def quartic (a b c : ℝ) : ℝ[X] := X^4 + C a * X^2 + C b * X + C c

def row (t : ℝ[X]) (j : ℕ) : ℝ[X] := t^(j/4)*X^(j%4)

lemma quartic_top (a b c : ℝ) : (quartic a b c).Monic ∧ (quartic a b c).natDegree = 4 := by
  have h : (C a * X^2 + (C b * X + C c)).natDegree < 4 := by
    compute_degree!
  rw [quartic,add_assoc,add_assoc]
  refine ⟨monic_X_pow_add (degree_le_natDegree.trans_lt (by exact_mod_cast h)),?_⟩
  rw [natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_X_pow];exact h),natDegree_X_pow]

lemma row_top (a b c : ℝ) (j : ℕ) :
    (row (quartic a b c) j).Monic ∧ (row (quartic a b c) j).natDegree = j := by
  obtain ⟨hm,hd⟩ := quartic_top a b c
  have h := hm.pow (j/4)
  unfold row
  refine ⟨h.mul (monic_X_pow _),?_⟩
  rw [natDegree_mul h.ne_zero (monic_X_pow _).ne_zero,natDegree_pow,hd,natDegree_X_pow]
  omega

lemma table (a b c τ : ℝ) :
    (C τ * X)^4 = -C a*C τ^2*(C τ * X)^2-C b*C τ^3*(C τ * X)+
      C τ^4*(quartic a b c-C c) := by
  unfold quartic
  ring

end
end StructureCompetition.Physical45
