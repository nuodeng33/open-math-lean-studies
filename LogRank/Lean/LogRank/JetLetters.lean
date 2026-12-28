module

public import LogRank.JetPositive

/-! Old words embed isometrically in the alphabet enlarged by one letter per matrix entry. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Jet

open Finset Matrix Moment
variable {Z : Type} {d : ℕ}

abbrev W (Z : Type) (d : ℕ) := Z ⊕ (Key Z d × Key Z d)

def old (w : Key Z d) : Key (W Z d) d :=
  ⟨w.val.map Sum.inl,by rw [List.length_map]; exact w.property⟩

theorem old_injective : Function.Injective (old (Z := Z) (d := d)) := by
  intro u v h
  apply Subtype.ext
  exact (List.map_injective_iff.mpr Sum.inl_injective) (congrArg Subtype.val h)

theorem old_empty (Z : Type) (d : ℕ) : old (empty Z d) = empty (W Z d) d := rfl

theorem old_eval (t : W Z d → ℝ) (w : Key Z d) :
    eval t (old w) = eval (fun i => t (.inl i)) w := by
  simp only [eval,old,List.map_map,Function.comp_def]

open scoped Classical in
def J (Z : Type) (d : ℕ) : Matrix (Key (W Z d) d) (Key Z d) ℝ :=
  Matrix.of fun w v => if w = old v then 1 else 0

variable [Fintype Z]

theorem J_read (w : Key (W Z d) d → ℝ) (v : Key Z d) :
    ((J Z d)ᵀ *ᵥ w) v = w (old v) := by
  classical
  change (∑ i, J Z d i v * w i) = _
  rw [sum_eq_single_of_mem (old v) (mem_univ _) (fun i _ hi => by simp [J,hi])]
  simp [J]

theorem J_write (v : Key Z d → ℝ) (w : Key Z d) :
    (J Z d *ᵥ v) (old w) = v w := by
  classical
  simp [mulVec,dotProduct,J,ite_mul,old_injective.eq_iff]

theorem J_eval (t : W Z d → ℝ) :
    (J Z d)ᵀ *ᵥ eval t = eval (fun i => t (.inl i)) := by
  funext w
  rw [J_read,old_eval]

theorem J_left (v : Key Z d → ℝ) : (J Z d)ᵀ *ᵥ J Z d *ᵥ v = v := by
  funext w
  rw [J_read,J_write]

theorem J_isometry (v : Key Z d → ℝ) : test (J Z d) v = v ⬝ᵥ v := by
  rw [test_cov,← mulVec_mulVec,J_left]

theorem J_contractive (Z : Type) [Fintype Z] (d : ℕ) : Contractive (J Z d) :=
  fun v => (J_isometry v).le

end LogRank.Jet
