module

public import StructureCompetition.BinaryForms.Strict
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Data.Nat.Choose.Sum

/-! Full binary arrays. A subset of positions records where the second basis vector occurs. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

abbrev Word (d : ℕ) := Finset (Fin d)
abbrev ArrayTensor (d : ℕ) := Word d → ℝ

def Symmetric (d : ℕ) (A : ArrayTensor d) :=
  ∀ (σ : Equiv.Perm (Fin d)) (S : Word d), A (S.map σ.toEmbedding)=A S

def tensor (d : ℕ) (P : ℝ[X]) : ArrayTensor d :=
  fun S => P.coeff S.card / (d.choose S.card:ℝ)

variable {d : ℕ} {P Q : ℝ[X]} {A : ArrayTensor d}

theorem word_count (d : ℕ) : Fintype.card (Word d)=2^d := by
  unfold Word
  rw [Fintype.card_finset,Fintype.card_fin]

theorem word_bound (S : Word d) : S.card≤d := by
  simpa only [Fintype.card_fin] using Finset.card_le_univ S

theorem word_weight (S : Word d) : (d.choose S.card:ℝ)≠0 := by
  exact_mod_cast (Nat.choose_pos (word_bound S)).ne'

theorem tensor_symmetric (d : ℕ) (P : ℝ[X]) : Symmetric d (tensor d P) :=
  fun _ _ => by simp [tensor]

theorem Symmetric.depends_card (h : Symmetric d A) {S T : Word d} (he : S.card=T.card) :
    A T=A S := by
  obtain ⟨σ,rfl⟩ := Equiv.Perm.exists_map_finset_eq S T he
  exact h σ S

def sliceSum (A : ArrayTensor d) (j : ℕ) :=
  ∑ S ∈ Finset.univ.powersetCard j, A S

def toForm (A : ArrayTensor d) :=
  ∑ j ∈ Finset.range (d+1), C (sliceSum A j)*X^j

theorem toForm_degree (A : ArrayTensor d) : Form d (toForm A) := by
  refine natDegree_sum_le_of_forall_le _ _ (fun j hj => ?_)
  exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ (Finset.mem_range.mp hj))

theorem toForm_coeff (A : ArrayTensor d) {j : ℕ} (hj : j≤d) :
    (toForm A).coeff j=sliceSum A j := by
  rw [toForm,finsetSum_coeff,Finset.sum_eq_single j,coeff_C_mul_X_pow,ite_eq_left rfl]
  · intro i _ ne
    rw [coeff_C_mul_X_pow,ite_eq_right ne.symm]
  exact fun hn => (hn (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).elim

theorem Symmetric.entry (h : Symmetric d A) (S : Word d) :
    sliceSum A S.card=(d.choose S.card:ℝ)*A S := by
  unfold sliceSum
  rw [Finset.sum_congr rfl (g := fun _ => A S) (fun T ht =>
    h.depends_card (Finset.mem_powersetCard.mp ht).2.symm),Finset.sum_const,
    Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem Symmetric.represented (h : Symmetric d A) : tensor d (toForm A)=A := by
  funext S
  rw [tensor,toForm_coeff _ (word_bound S),h.entry,mul_div_cancel_left₀ _ (word_weight S)]

theorem Form.recovered (hp : Form d P) : toForm (tensor d P)=P := by
  ext j
  by_cases hj : j≤d
  · obtain ⟨S,hs⟩ := Finset.powersetCard_nonempty.mpr
      (show j≤(Finset.univ : Word d).card by simpa)
    rw [←(Finset.mem_powersetCard.mp hs).2,toForm_coeff _ (word_bound S),
      (tensor_symmetric _ _).entry,tensor,mul_div_cancel₀ _ (word_weight S)]
  rw [(toForm_degree _).coeff_zero (by omega : d<j),hp.coeff_zero (by omega : d<j)]

theorem tensor_bijective (d : ℕ) :
    Set.BijOn (tensor d) {P | Form d P} {A | Symmetric d A} := by
  refine ⟨fun _ _ => tensor_symmetric _ _,fun P hp Q hq he => ?_,
    fun A ha => ⟨toForm A,toForm_degree _,Symmetric.represented ha⟩⟩
  exact (Form.recovered hp).symm.trans ((congrArg toForm he).trans (Form.recovered hq))

end
end StructureCompetition.BinaryForms
