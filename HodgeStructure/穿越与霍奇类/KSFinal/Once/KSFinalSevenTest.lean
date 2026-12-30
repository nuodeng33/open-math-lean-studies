import KSFinalSeven

namespace KSFinal
noncomputable section
open Forms KSFull
namespace Actual

local instance : Invertible (2:ℚ) := invertibleOfNonzero (by norm_num)


variable (L : Type*) [Field L] [CharZero L]

theorem base_injective : Function.Injective (base L) := by
  intro a b h
  ext i j
  exact (Rat.castHom L).injective (congrArg (fun X : M L => X i j) h)

theorem expand_axis (d : ℚ) (i : Fin 8) :
    (fibre L).vec (includeV L d (axis L i)) = base L (eV d i) := by
  rw [expandV]
  simp [axis,Pi.single_apply,ite_smul]

theorem expand_test (d : ℚ) (i : Probe) :
    (fibre L).vec (includeV L d (test L d i)) =
      ((coefficients d i).1:L) • base L (eV d 1) +
      ((coefficients d i).2:L) • base L (eV d i.val) := by
  rw [expandV]
  simp only [test,Pi.add_apply,Pi.smul_apply,add_smul,Finset.sum_add_distrib,
    smul_assoc,← Finset.smul_sum]
  rw [← expandV,← expandV,expand_axis,expand_axis]

def passes (d : ℚ) (z : QMat) : Prop :=
  ∀ i : Probe, intertwines L d (test L d i) (axis L 2) z

theorem probe_pair (d : ℚ) (z : QMat) (h : passes L d z) (i : Fin 8) (hi : i ≠ 2) :
    eV d i * eV d 2 * z = z * (eV d i * eV d 2) := by
  let j : Probe := ⟨i,hi⟩
  have h1 := h first
  rw [test_first,intertwines,periodV,KSClifford.System.rotation,
     expand_axis,expand_axis] at h1
  have h2 := h j
  rw [intertwines,periodV,KSClifford.System.rotation,expand_test,expand_axis,
    add_mul,smul_mul_assoc,smul_mul_assoc,add_mul,mul_add,smul_mul_assoc,
    smul_mul_assoc,mul_smul_comm,mul_smul_comm,h1] at h2
  have hn : ((coefficients d j).2:L) ≠ 0 := by exact_mod_cast coefficient_nonzero d j
  apply base_injective L
  simp only [map_mul]
  exact smul_right_injective _ hn (add_left_cancel h2)

theorem tests_shared {d : ℚ} (hd : d ≠ 0) (z : QMat) (h : passes L d z) :
    (system hd).shared 0 z.transpose := by
  let F := system hd
  have hi (i : Fin 8) : F.τ (Fin.succ 2) z.transpose = F.τ (Fin.succ i) z.transpose := by
    by_cases he : i=2
    · rw [he]
    apply (F.product_criterion _ _ _).mp
    have hw := congrArg Matrix.transpose (probe_pair L d z h i he)
    simp only [Matrix.transpose_mul] at hw
    exact hw.symm
  have ha (i : Axis) : i ≠ 0 → F.τ (Fin.succ 2) z.transpose = F.τ i z.transpose := by
    refine Fin.cases (fun h => (h rfl).elim) (fun x _ => hi x) i
  exact fun i h1 j h2 => (ha i h1).symm.trans (ha j h2)

end Actual

end
end KSFinal
