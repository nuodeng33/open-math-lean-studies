module

public import LogRank.SquareAdvMeasure
public import LogRank.JetRestriction

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square

open Equiv Finset Matrix
open Jet Compression

variable {X Z : Type} {d k : ℕ}

theorem old_length (w : Key Z d) : (old w).val.length = w.val.length :=
  List.length_map _

theorem old_append (a b : Key Z d) (h : a.val.length + b.val.length ≤ d) :
    old (Jet.append a b h) = Jet.append (old a) (old b) (by simpa only [old_length] using h) := by
  apply Subtype.ext
  exact List.map_append

variable [Fintype Z]

theorem J_empty (f : Key Z d → ℝ) :
    (J Z d *ᵥ f) (empty (W Z d) d) = f (empty Z d) := J_write f (empty Z d)

theorem J_degree {f : Key Z d → ℝ} (hf : DegreeLE f k) :
    DegreeLE (J Z d *ᵥ f) k := by
  intro a ha
  refine sum_eq_zero fun b _ => ?_
  by_cases he : a = old b
  · have hn := old_length b
    rw [he,hn] at ha
    exact mul_eq_zero_of_right _ (hf b ha)
  exact mul_eq_zero_of_left (by simp [Jet.J,he]) _

theorem J_en (f : Key Z d → ℝ) :
    en (J Z d *ᵥ f) = en f := J_isometry _

theorem J_value (z : X → Z → ℝ) (R : X → Op Z d) (S : ℝ) (x i : X)
    (f : Key Z d → ℝ) :
    Jet.eval (widen z R S i-widen z R S x) ⬝ᵥ (J Z d *ᵥ f) =
      Jet.eval (z i-z x) ⬝ᵥ f := by
  rw [adjoint,J_widen_eval]

theorem J_merge_entry (w : Key (W Z d) d) (a b : Key Z d) :
    (J Z d * merge Z d) w (a,b) = merge (W Z d) d w (old a,old b) := by
  classical
  rcases le_or_gt (a.val.length + b.val.length) d with h|h
  · have he : (old a).val.length + (old b).val.length ≤ d := by
      simpa only [old_length] using h
    rw [Matrix.mul_apply,merge_good _ _ _ he,← old_append a b h]
    simp [merge_good _ _ _ h,mul_ite,Jet.J]
  have he : d < (old a).val.length + (old b).val.length := by
    simpa only [old_length] using h
  simp [Matrix.mul_apply,merge_too_long _ _ _ h,merge_too_long _ _ _ he]

theorem J_merge :
    J Z d * merge Z d = merge (W Z d) d * kronecker (J Z d) (J Z d) := by
  classical
  ext w p
  obtain ⟨a,b⟩ := p
  rw [J_merge_entry,Matrix.mul_apply]
  rw [sum_eq_single_of_mem (old a,old b) (mem_univ _) (fun p _ hp => ?_)]
  · change _ = _ * (J Z d (old a) a * J Z d (old b) b)
    simp [Jet.J]
  change _ * (J Z d p.1 a * J Z d p.2 b) = 0
  by_cases h : p.1 = old a
  · have hz : p.2 ≠ old b := fun h' => hp (Prod.ext h h')
    simp [Jet.J,hz]
  simp [Jet.J,h]

theorem J_concat (f g : Key Z d → ℝ) :
    J Z d *ᵥ concat f g = concat (J Z d *ᵥ f) (J Z d *ᵥ g) := by
  rw [concat,mulVec_mulVec,J_merge,← mulVec_mulVec,kron_tens,concat]

theorem J_quadratic (f : Key Z d → ℝ) (a : ℝ) :
    J Z d *ᵥ (concat f f + a • f) =
      concat (J Z d *ᵥ f) (J Z d *ᵥ f) + a • (J Z d *ᵥ f) := by
  rw [mulVec_add,mulVec_smul,J_concat]

end LogRank.Square
