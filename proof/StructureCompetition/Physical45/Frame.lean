module

public import StructureCompetition.Physical45.Degrees

/-! NIL-PHYSICAL-44. Unit triangular conversion between slot and ordinary coordinates. -/
@[expose] public section
namespace StructureCompetition.Physical45
open Polynomial IsolatedGaps
open scoped Polynomial
noncomputable section

variable {a b c τ : ℝ} {p q t : ℝ[X]} {j : ℕ}

def readLin : ℝ[X] →ₗ[ℝ] Ambient where
  toFun := coordinates 45
  map_add' p q := by ext i;simp [coordinates]
  map_smul' k p := by ext i;simp [coordinates]

def rebuild (t : ℝ[X]) : Ambient →ₗ[ℝ] ℝ[X] where
  toFun u := ∑ i : Fin 45, u i • row t i
  map_add' u v := by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' k u := by simp [Finset.smul_sum,smul_smul]

def frame (t : ℝ[X]) : Ambient →ₗ[ℝ] Ambient := readLin.comp (rebuild t)

lemma frame_apply (t : ℝ[X]) (u : Ambient) (i : Fin 45) :
    frame t u i = ∑ j : Fin 45, u j * (row t j).coeff i := by
  change (∑ j : Fin 45, u j • row t j).coeff i = _
  simp [smul_eq_C_mul]

lemma row_diag (a b c : ℝ) (j : ℕ) : (row (quartic a b c) j).coeff j = 1 := by
  have h := (row_top a b c j).1.coeff_natDegree
  rwa [(row_top a b c j).2] at h

lemma row_lower (a b c : ℝ) {i j : ℕ} (h : j < i) :
    (row (quartic a b c) j).coeff i = 0 :=
  coeff_eq_zero_of_natDegree_lt ((row_top a b c j).2.trans_lt h)

lemma frame_injective (a b c : ℝ) : Function.Injective (frame (quartic a b c)) := by
  rw [injective_iff_map_eq_zero]
  intro x he
  by_contra hn
  let F := Finset.univ.filter (fun i => x i ≠ 0)
  have ne : F.Nonempty := by
    by_contra h
    apply hn
    ext i
    exact by_contra fun hi => h ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  let m := F.max' ne
  have hm := (Finset.mem_filter.mp (F.max'_mem ne)).2
  have step := congrFun he m
  rw [frame_apply,Finset.sum_eq_single m] at step
  · rw [row_diag,mul_one] at step
    exact hm step
  · intro i _ hne
    by_cases hz : x i = 0
    · rw [hz,zero_mul]
    have le : i ≤ m := F.le_max' i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩)
    have lt : i.val < m.val := Fin.lt_def.mp (lt_of_le_of_ne le hne)
    rw [row_lower a b c lt,mul_zero]
  simp

def changeBasis (a b c : ℝ) : Ambient ≃ₗ[ℝ] Ambient :=
  LinearEquiv.ofBijective (frame (quartic a b c))
    ⟨frame_injective a b c,LinearMap.injective_iff_surjective.mp (frame_injective a b c)⟩

end
end StructureCompetition.Physical45
