module

public import StructureCompetition.TranslatedMatrices.Rank

/-! The first Pascal rows span all products of the required number of linear factors. -/
@[expose] public section
namespace StructureCompetition.TranslatedMatrices
open Matrix Module Set Topology Filter
open scoped BigOperators Classical
noncomputable section

variable {n : ℕ}

def pascal (n j : ℕ) : Vec n := fun i => i.val.choose j

def bands (n d : ℕ) : Space n := Submodule.span ℝ {x | ∃ j ≤ d, pascal n j = x}

def cutoff (D : Finset (Fin n)) : Vec n := fun i => ∏ j ∈ D, ((i.val : ℝ) - j.val)

variable {d r : ℕ} {D : Finset (Fin n)} {i : Fin n}

lemma pascal_mem {j : ℕ} (hj : j ≤ d) : pascal n j ∈ bands n d :=
  Submodule.subset_span ⟨j,hj,rfl⟩

lemma bands_mono (h : r ≤ d) : bands n r ≤ bands n d := by
  apply Submodule.span_mono
  rintro _ ⟨j,hj,rfl⟩
  exact ⟨j,hj.trans h,rfl⟩

lemma pascal_step (n j : ℕ) (a : ℝ) :
    (fun i : Fin n => (i.val - a) * pascal n j i) =
    ((j:ℝ) - a) • pascal n j + ((j:ℝ)+1) • pascal n (j+1) := by
  funext i
  have h := congrArg (Nat.cast : ℕ → ℝ) (Nat.add_one_mul_choose_eq i.val j)
  rw [Nat.choose_succ_succ'] at h
  push_cast at h
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,pascal]
  linarith

lemma bands_linear {x : Vec n} (hx : x ∈ bands n d) (a : ℝ) :
    (fun i : Fin n => (i.val - a)*x i) ∈ bands n (d+1) := by
  unfold bands at hx
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨j,hj,rfl⟩ := h
    rw [pascal_step]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (pascal_mem (by omega)))
      (Submodule.smul_mem _ _ (pascal_mem (by omega)))
  | zero =>
    simp only [Pi.zero_apply,mul_zero]
    exact (bands n (d+1)).zero_mem
  | add x y _ _ ix iy =>
    simp only [Pi.add_apply,mul_add]
    exact Submodule.add_mem _ ix iy
  | smul c x _ ih =>
    simp only [Pi.smul_apply,smul_eq_mul,mul_left_comm _ c]
    exact Submodule.smul_mem _ c ih

lemma cutoff_mem (D : Finset (Fin n)) : cutoff D ∈ bands n D.card := by
  induction D using Finset.induction with
  | empty =>
    have he : cutoff (∅ : Finset (Fin n)) = pascal n 0 := by ext; simp [cutoff,pascal]
    rw [he,Finset.card_empty]
    exact pascal_mem le_rfl
  | @insert j D hj ih =>
    rw [Finset.card_insert_of_notMem hj]
    have he : cutoff (insert j D) = fun i => ((i.val:ℝ) - j.val) * cutoff D i := by
      ext
      simp [cutoff,Finset.prod_insert hj]
    rw [he]
    exact bands_linear ih _

lemma cutoff_zero (h : i ∈ D) : cutoff D i = 0 :=
  Finset.prod_eq_zero h (sub_self _)

lemma cutoff_ne (h : i ∉ D) : cutoff D i ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun j hj => sub_ne_zero.mpr ?_
  exact_mod_cast show i.val ≠ j.val from fun e => h ((Fin.ext e).symm ▸ hj)

end

end StructureCompetition.TranslatedMatrices
