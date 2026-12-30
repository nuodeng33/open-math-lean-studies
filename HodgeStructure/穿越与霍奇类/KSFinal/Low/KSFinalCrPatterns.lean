import KSFinalCubicPoint

namespace KSFinal
noncomputable section
namespace Criterion
open Forms

variable {N : Type} [Fintype N] [DecidableEq N]
local instance : Invertible (2:ℚ) := invertibleOfNonzero (by norm_num)


abbrev Mat (N : Type) := Square ℚ N
abbrev Op (N : Type) := Module.End ℚ (Mat N)
abbrev Four (N : Type) := Fourth ℚ N

def sandwich (a b : Mat N) : Op N :=
  LinearMap.mulRight ℚ b * LinearMap.mulLeft ℚ a

def collapse (a b : Mat N) : Op N :=
  ((tr ℚ N).comp (LinearMap.mulLeft ℚ a)).smulRight b

theorem sand_val (a b x : Mat N) : sandwich a b x=a*x*b := rfl

theorem collapsed (a b x : Mat N) : collapse a b x = (a*x).trace • b := rfl

variable (C : (Mat N)ˣ) (hc : C.val.transpose = -C.val) (H : Subalgebra ℚ (Mat N))

def primitive : Set (Op N) :=
  {A | A=(adjoint C hc).ρ ∨ A=(tr ℚ N).smulRight 1 ∨
    ∃ z ∈ H, A=LinearMap.mulLeft ℚ z ∨ A=LinearMap.mulRight ℚ z}

def free := Algebra.adjoin ℚ (primitive C hc H)

def pattern : Set (Op N) :=
  {A | ∃ a∈H, ∃ b∈H,
    A=sandwich a b ∨ A=sandwich a b*(adjoint C hc).ρ ∨ A=collapse a b}

def forms := Submodule.span ℚ (pattern C hc H)

def stable (P : Submodule ℚ (Op N)) : Subalgebra ℚ (Op N) where
  carrier := {A | ∀ B∈P, A*B∈P}
  add_mem' := by
    intro A B ha hb X hx
    rw [add_mul]
    exact P.add_mem (ha _ hx) (hb _ hx)
  mul_mem' := by
    intro A B ha hb X hx
    rw [mul_assoc]
    exact ha _ (hb _ hx)
  zero_mem' := by
    intro X _
    rw [zero_mul]
    exact P.zero_mem
  one_mem' := by
    intro X hx
    rw [one_mul]
    exact hx
  algebraMap_mem' := by
    intro x X hx
    rw [Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul]
    exact P.smul_mem _ hx

theorem preserves (A : Op N)
    (h : ∀ B∈pattern C hc H, A*B∈pattern C hc H) : A∈stable (forms C hc H) := by
  intro B hB
  induction hB using Submodule.span_induction with
  | mem X hX => exact Submodule.subset_span (h X hX)
  | zero =>
    rw [mul_zero]
    exact (forms C hc H).zero_mem
  | add X Y _ _ hx hy =>
    rw [mul_add]
    exact (forms C hc H).add_mem hx hy
  | smul t X _ hx =>
    rw [mul_smul_comm]
    exact (forms C hc H).smul_mem _ hx

theorem left (z : Mat N) (hz : z∈H) : LinearMap.mulLeft ℚ z ∈ stable (forms C hc H) := by
  apply preserves
  rintro A ⟨a,ha,b,hb,h⟩
  rcases h with rfl|rfl|rfl
  · refine ⟨z*a,H.mul_mem hz ha,b,hb,Or.inl ?_⟩
    apply LinearMap.ext
    intro x
    change z*(a*x*b)=z*a*x*b
    simp only [mul_assoc]
  · refine ⟨z*a,H.mul_mem hz ha,b,hb,Or.inr (Or.inl ?_)⟩
    apply LinearMap.ext
    intro x
    change z*(a*((adjoint C hc).ρ x)*b)=z*a*((adjoint C hc).ρ x)*b
    simp only [mul_assoc]
  · refine ⟨a,ha,z*b,H.mul_mem hz hb,Or.inr (Or.inr ?_)⟩
    apply LinearMap.ext
    intro x
    change z * ((a*x).trace • b) = (a*x).trace • (z*b)
    rw [mul_smul_comm]

theorem right (z : Mat N) (hz : z∈H) : LinearMap.mulRight ℚ z ∈ stable (forms C hc H) := by
  apply preserves
  rintro A ⟨a,ha,b,hb,h⟩
  rcases h with rfl|rfl|rfl
  · refine ⟨a,ha,b*z,H.mul_mem hb hz,Or.inl ?_⟩
    exact LinearMap.ext fun x => mul_assoc (a*x) b z
  · refine ⟨a,ha,b*z,H.mul_mem hb hz,Or.inr (Or.inl ?_)⟩
    exact LinearMap.ext fun x => mul_assoc (a*((adjoint C hc).ρ x)) b z
  · refine ⟨a,ha,b*z,H.mul_mem hb hz,Or.inr (Or.inr ?_)⟩
    exact LinearMap.ext fun x => smul_mul_assoc (a*x).trace b z

end Criterion
end
end KSFinal
