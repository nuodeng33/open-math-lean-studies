module

public import LogRank.SquareAdvEmbed

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square

open Equiv Finset Matrix
open Jet Compression

variable {X Z I : Type} [Fintype Z] {d k : ℕ}

/-- Orthogonality to all the evaluation columns is exactly the vanishing
condition needed to start the iteration. -/
theorem vanishes_iff (z : X → Z → ℝ) (x : X) (p : Matrix (Key Z d) I ℝ) :
    E (d := d) z x * p = 0 ↔ ∀ (i : X) (j : I), Jet.eval (z i-z x) ⬝ᵥ p.col j = 0 := by
  constructor
  · intro h i j
    have hz : E (d := d) z x *ᵥ p.col j = 0 := by
      funext a
      exact congrArg (fun M : Matrix (Key Z d) I ℝ => M a j) h
    have he : Jet.eval (z i-z x) ⬝ᵥ (E (d := d) z x *ᵥ p.col j) = 0 := by rw [hz,dotProduct_zero]
    rwa [adjoint,E_symm,E_eval] at he
  intro h
  have ho (j : I) (u : Key Z d → ℝ) (hu : u ∈ space z x) : u ⬝ᵥ p.col j = 0 := by
    rw [space] at hu
    induction hu using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨i,rfl⟩ := hv
      exact h i j
    | zero => exact zero_dotProduct _
    | add a b _ _ ha hb => rw [add_dotProduct,ha,hb,zero_add]
    | smul c a _ ha => rw [smul_dotProduct,ha,smul_zero]
  classical
  ext a j
  have hv : (E (d := d) z x).col a ∈ space (d := d) z x := by
    rw [← mulVec_single_one]
    exact E_mem _ _ _
  have hh : E (d := d) z x a = (E (d := d) z x).col a := by
    exact congrArg (fun M : Op Z d => M a) (E_symm z x).symm
  change E (d := d) z x a ⬝ᵥ p.col j = 0
  rw [hh]
  exact ho j _ hv

def scalarColumn (q : Key Z d → ℝ) : Matrix (Key Z d) Unit ℝ :=
  Matrix.of fun a _ => q a

theorem single_vanishes (z : X → Z → ℝ) (x : X) (q : Key Z d → ℝ) (c : ℝ)
    (hq : ∀ i, Jet.eval (z i-z x) ⬝ᵥ q = 0) :
    E (d := d) z x * (c • scalarColumn q) = 0 := by
  rw [Matrix.mul_smul,(vanishes_iff z x (scalarColumn q)).mpr (fun i _ => hq i),smul_zero]

theorem quadratic_vanishes (z : X → Z → ℝ) (x : X) {f : Key Z d → ℝ} (a c : ℝ)
    (hf : DegreeLE f k) (hd : 2*k ≤ d)
    (hval : ∀ i, Jet.eval (z i-z x) ⬝ᵥ f = 0 ∨ Jet.eval (z i-z x) ⬝ᵥ f = -a) :
    E (d := d) z x * (c • scalarColumn (concat f f + a • f)) = 0 := by
  apply single_vanishes
  intro i
  rw [dotProduct_add,concat_eval _ hf hf (by omega),dotProduct_smul,smul_eq_mul]
  rcases hval i with h|h <;> rw [h] <;> ring

theorem J_scalarColumn (q : Key Z d → ℝ) (c : ℝ) :
    J Z d * (c • scalarColumn q) = c • scalarColumn (J Z d *ᵥ q) := by
  rw [Matrix.mul_smul]
  rfl

end LogRank.Square
