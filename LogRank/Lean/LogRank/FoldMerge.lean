module

public import LogRank.FoldPull

/-! Concatenated coefficients commute with extension by zero. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Fold

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Grade Rounds
variable {X Y Z V I L H : Type} [Fintype Z] [Fintype V] [Fintype I] [Fintype L] [Fintype H]
    {d G j k r b B c : ℕ} {γ β D τ ξ S : ℝ}
    {w : Z → ℕ} {u : V → ℕ} {z : X → Z → ℝ} {z' : X → V → ℝ}
    {x : X} {K m n h l W a N t : ℕ}

variable (e : Z ↪ V)

omit [Fintype Z] [Fintype V] in
theorem along_append (a b : Key Z d) (h : a.val.length + b.val.length ≤ d) :
    along d e (Jet.append a b h) =
      Jet.append (along d e a) (along d e b) (by simpa only [along_length] using h) := by
  apply Subtype.ext
  exact List.map_append

omit [Fintype V] in
theorem inject_merge_entry (w : Key (V) d) (a b : Key Z d) :
    (inject d e * merge Z d) w (a,b) = merge (V) d w (along d e a,along d e b) := by
  classical
  rcases le_or_gt (a.val.length + b.val.length) d with h|h
  · have he : (along d e a).val.length + (along d e b).val.length ≤ d := by
      simpa only [along_length] using h
    rw [Matrix.mul_apply,merge_good _ _ _ he,← along_append e a b h]
    simp [merge_good _ _ _ h,mul_ite,inject]
  have he : d < (along d e a).val.length + (along d e b).val.length := by
    simpa only [along_length] using h
  simp [Matrix.mul_apply,merge_too_long _ _ _ h,merge_too_long _ _ _ he]

theorem inject_merge :
    inject d e * merge Z d = merge (V) d * kronecker (inject d e) (inject d e) := by
  classical
  ext w p
  obtain ⟨a,b⟩ := p
  rw [inject_merge_entry,Matrix.mul_apply]
  rw [sum_eq_single_of_mem (along d e a,along d e b) (mem_univ _) (fun p _ hp => ?_)]
  · change _ = _ * (inject d e (along d e a) a * inject d e (along d e b) b)
    simp [inject]
  change _ * (inject d e p.1 a * inject d e p.2 b) = 0
  by_cases h : p.1 = along d e a
  · have hz : p.2 ≠ along d e b := fun h' => hp (Prod.ext h h')
    simp [inject,hz]
  simp [inject,h]

theorem inject_concat (f g : Key Z d → ℝ) :
    inject d e *ᵥ concat f g = concat (inject d e *ᵥ f) (inject d e *ᵥ g) := by
  rw [concat,mulVec_mulVec,inject_merge,← mulVec_mulVec,kron_tens,concat]

theorem inject_quadratic (f : Key Z d → ℝ) (a : ℝ) :
    inject d e *ᵥ (concat f f + a • f) =
      concat (inject d e *ᵥ f) (inject d e *ᵥ f) + a • (inject d e *ᵥ f) := by
  rw [mulVec_add,mulVec_smul,inject_concat]

end LogRank.Fold
