module

public import TR03.Schur
public import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Positivity

/-!
The max-min and elementary-symmetric expressions of TR-03.
There is a single orientation for all subsets. We retain the entire
orthogonal group, including the orientation reversing component.
-/
@[expose] public section
set_option autoImplicit false
noncomputable section

namespace TR03
open Matrix Finset
open scoped Matrix.Norms.L2Operator
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}

abbrev Ortho (ι : Type*) [Fintype ι] [DecidableEq ι] := orthogonalGroup ι ℝ

abbrev Pick (ι : Type*) (k : ℕ) := {I : Finset ι // I.card = k}

def Positive (l : ι → ℝ) : Prop := ∀ i, 0 < l i

def gram (l : ι → ℝ) (V : Ortho ι) : Sq ι := V.valᵀ * diagonal l * V.val

def best (k : ℕ) (K : Sq ι) : ℝ := sInf (Set.range fun I : Pick ι k => err K I.val)

def x (k : ℕ) (l : ι → ℝ) : ℝ := sSup (Set.range fun V : Ortho ι => best k (gram l V))

def elem (s : Finset ι) (k : ℕ) (l : ι → ℝ) : ℝ :=
  ∑ I ∈ powersetCard k s, ∏ i ∈ I, l i

def y (k : ℕ) (l : ι → ℝ) : ℝ := (k + 1 : ℝ) * (elem univ (k+1) l / elem univ k l)

def ratios (n k : ℕ) : Set ℝ :=
  {z | ∃ l : Fin n → ℝ, Positive l ∧ z = y k l / x k l}

def R (n k : ℕ) := sSup (ratios n k)

theorem pick_card (ι : Type*) [Fintype ι] (k : ℕ) :
    Fintype.card (Pick ι k) = (Fintype.card ι).choose k :=
  Fintype.card_finset_len k

omit [DecidableEq ι] in
theorem pick_exists (hk : k ≤ Fintype.card ι) : Nonempty (Pick ι k) :=
  Fintype.card_pos_iff.mp ((pick_card ι k).symm ▸ Nat.choose_pos hk)

theorem orth (V : Ortho ι) : V.valᵀ * V.val = 1 :=
  (mem_orthogonalGroup_iff' _ _).mp V.property

theorem orth' (V : Ortho ι) : V.val * V.valᵀ = 1 :=
  (mem_orthogonalGroup_iff _ _).mp V.property

theorem gram_pos {l : ι → ℝ} (hl : Positive l) (V : Ortho ι) : (gram l V).PosDef := by
  have hv : Function.Injective V.val.mulVec := by
    intro u v h
    simpa only [mulVec_mulVec,orth,one_mulVec] using congrArg V.valᵀ.mulVec h
  simpa only [gram,conjTranspose_eq_transpose_of_trivial] using
    (PosDef.diagonal hl).conjTranspose_mul_mul_same hv

theorem gram_inv {l : ι → ℝ} (hl : Positive l) (V : Ortho ι) :
    (gram l V)⁻¹ = gram (fun i => (l i)⁻¹) V := by
  have hd : diagonal (fun i => (l i)⁻¹) * diagonal l = 1 := by
    rw [diagonal_mul_diagonal]
    simpa only [inv_mul_cancel₀ (hl _).ne'] using (diagonal_one (n := ι) (α := ℝ))
  apply inv_eq_left_inv
  unfold gram
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc V.val,orth',Matrix.one_mul,← Matrix.mul_assoc _ (diagonal l),
    hd,Matrix.one_mul,orth]

theorem continuous_errors {l : ι → ℝ} (hl : Positive l) (I : Finset ι) :
    Continuous fun V : Ortho ι => err (gram l V) I := by
  have hv : Continuous (fun V : Ortho ι => V.val) := continuous_subtypeVal
  have hg : Continuous (gram l) :=
    (hv.matrix_transpose.matrix_mul continuous_const).matrix_mul hv
  have hs : Continuous (fun V : Ortho ι => principal (gram l V) I) :=
    hg.matrix_submatrix Subtype.val Subtype.val
  have hi : Continuous (fun V : Ortho ι => (principal (gram l V) I)⁻¹) := by
    simp only [Matrix.inv_def,Ring.inverse_eq_inv]
    exact (hs.matrix_det.inv₀ fun V =>
      (pos_principal (gram_pos hl V) I).det_pos.ne').smul hs.matrix_adjugate
  exact (hg.sub (((hg.matrix_submatrix id Subtype.val).matrix_mul hi).matrix_mul
    (hg.matrix_submatrix Subtype.val id))).matrix_trace

theorem best_attained (hk : k ≤ Fintype.card ι) (K : Sq ι) :
    ∃ I : Pick ι k, best k K = err K I.val ∧ ∀ J : Pick ι k, err K I.val ≤ err K J.val := by
  let _ := pick_exists hk
  obtain ⟨I,hI⟩ := Finite.exists_min fun I : Pick ι k => err K I.val
  refine ⟨I,IsLeast.csInf_eq ?_,hI⟩
  exact ⟨⟨I,rfl⟩,by rintro _ ⟨J,rfl⟩; exact hI J⟩

theorem best_le (K : Sq ι) (I : Pick ι k) : best k K ≤ err K I.val := by
  have hk : k ≤ Fintype.card ι := I.property ▸ card_le_univ I.val
  obtain ⟨J,he,h⟩ := best_attained hk K
  exact he.le.trans (h I)

theorem le_best_iff (hk : k ≤ Fintype.card ι) (K : Sq ι) (c : ℝ) :
    c ≤ best k K ↔ ∀ I : Pick ι k, c ≤ err K I.val := by
  refine ⟨fun h I => h.trans (best_le K I), fun h => ?_⟩
  obtain ⟨I,he,_⟩ := best_attained hk K
  exact (h I).trans_eq he.symm

theorem continuous_best {l : ι → ℝ} (hl : Positive l) (hk : k ≤ Fintype.card ι) :
    Continuous fun V : Ortho ι => best k (gram l V) := by
  let _ := pick_exists hk
  let f (I : Pick ι k) (V : Ortho ι) := err (gram l V) I.val
  have hc : Continuous (univ.inf' univ_nonempty f) :=
    Continuous.finset_inf' _ fun I _ => continuous_errors hl I.val
  apply hc.congr
  have hlower : (fun V => best k (gram l V)) ≤ univ.inf' univ_nonempty f :=
    le_inf' _ _ fun J _ _ => best_le _ J
  intro V
  obtain ⟨I,he,_⟩ := best_attained hk (gram l V)
  exact le_antisymm (((inf'_le f (mem_univ I)) V).trans_eq he.symm) (hlower V)

theorem x_attained {l : ι → ℝ} (hl : Positive l) (hk : k ≤ Fintype.card ι) :
    ∃ V : Ortho ι, x k l = best k (gram l V) ∧
      ∀ W : Ortho ι, best k (gram l W) ≤ best k (gram l V) := by
  obtain ⟨V,_,hV⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (continuous_best hl hk).continuousOn
  refine ⟨V,IsGreatest.csSup_eq ?_,fun W => hV (Set.mem_univ W)⟩
  exact ⟨⟨V,rfl⟩,by rintro _ ⟨W,rfl⟩; exact hV (Set.mem_univ W)⟩

theorem le_x_iff {l : ι → ℝ} (hl : Positive l) (hk : k ≤ Fintype.card ι) (c : ℝ) :
    c ≤ x k l ↔ ∃ V : Ortho ι, ∀ I : Pick ι k, c ≤ err (gram l V) I.val := by
  obtain ⟨V,he,h⟩ := x_attained hl hk
  rw [he]
  exact ⟨fun h' => ⟨V,(le_best_iff hk _ _).mp h'⟩,fun ⟨W,hW⟩ =>
    ((le_best_iff hk _ _).mpr hW).trans (h W)⟩

theorem x_le_iff {l : ι → ℝ} (hl : Positive l) (hk : k ≤ Fintype.card ι) (c : ℝ) :
    x k l ≤ c ↔ ∀ V : Ortho ι, ∃ I : Pick ι k, err (gram l V) I.val ≤ c := by
  obtain ⟨V,he,h⟩ := x_attained hl hk
  rw [he]
  constructor
  · intro hb W
    obtain ⟨I,hi,_⟩ := best_attained hk (gram l W)
    exact ⟨I,hi.ge.trans ((h W).trans hb)⟩
  intro hh
  obtain ⟨I,hI⟩ := hh V
  exact (best_le _ I).trans hI

theorem x_pos {l : ι → ℝ} (hl : Positive l) (hk : k < Fintype.card ι) : 0 < x k l := by
  obtain ⟨V,he,_⟩ := x_attained hl hk.le
  obtain ⟨I,hi,_⟩ := best_attained hk.le (gram l V)
  rw [he,hi]
  exact error_pos (gram_pos hl V) (card_pos.mp (by rw [card_compl,I.property]; omega))

end TR03
