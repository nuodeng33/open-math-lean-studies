module

public import StructureCompetition.Physical45.Frame

/-! NIL-PHYSICAL-44. Exact inversion by 45 finite coordinates. Scaling is separate, including at zero. -/
@[expose] public section
namespace StructureCompetition.Physical45
open Polynomial IsolatedGaps
open scoped Polynomial
noncomputable section

variable {a b c τ : ℝ} {p q t : ℝ[X]} {j : ℕ}

def extract (a b c : ℝ) : ℝ[X] →ₗ[ℝ] Ambient :=
  (changeBasis a b c).symm.toLinearMap.comp readLin

def entry (a b c : ℝ) (j : ℕ) : ℝ[X] →ₗ[ℝ] ℝ :=
  if h : j < 45 then (LinearMap.proj (R := ℝ) ⟨j,h⟩).comp (extract a b c) else 0

def active (a b c τ : ℝ) (p : ℝ[X]) : Active :=
  fun i => entry a b c (slot i) p / τ^(slot i % 4)

lemma entry_fin (a b c : ℝ) (i : Fin 45) (p : ℝ[X]) :
    entry a b c i p = extract a b c p i := by
  simp [entry,i.isLt]

lemma extract_rebuild (a b c : ℝ) (u : Ambient) :
    extract a b c (rebuild (quartic a b c) u) = u :=
  (changeBasis a b c).symm_apply_apply u

lemma rebuild_height (a b c : ℝ) (u : Ambient) : (rebuild (quartic a b c) u).natDegree < 45 := by
  apply Nat.lt_succ_of_le
  rw [natDegree_le_iff_coeff_eq_zero]
  intro j hj
  change (∑ i : Fin 45, u i • row (quartic a b c) i).coeff j = 0
  rw [finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro i _
  rw [smul_eq_C_mul,coeff_C_mul,row_lower a b c (show i.val < j by omega),mul_zero]

lemma rebuild_extract (a b c : ℝ) (hp : p.natDegree < 45) :
    rebuild (quartic a b c) (extract a b c p) = p := by
  have eq : readLin (rebuild (quartic a b c) (extract a b c p)) = readLin p :=
    (changeBasis a b c).apply_symm_apply _
  rw [← make_inv (rebuild_height a b c (extract a b c p))]
  exact (congrArg make eq).trans (make_inv hp)

lemma rebuild_single (t : ℝ[X]) (i : Fin 45) (v : ℝ) :
    rebuild t (Pi.single i v) = v • row t i := by
  change ∑ j : Fin 45, (Pi.single i v : Ambient) j • row t j = _
  simp [Pi.single_apply,ite_smul]

lemma entry_row (a b c : ℝ) (i : ℕ) (hj : j < 45) :
    entry a b c i (row (quartic a b c) j) = if i = j then 1 else 0 := by
  have eq := extract_rebuild a b c (Pi.single ⟨j,hj⟩ 1)
  rw [rebuild_single,one_smul] at eq
  by_cases h : i < 45
  · rw [entry_fin a b c ⟨i,h⟩,eq]
    simp [Pi.single_apply]
  simp [entry,h,show i ≠ j by omega]

end
end StructureCompetition.Physical45
