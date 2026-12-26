module

public import TensorFrontiers.TR19.Five.Energy
public import TensorFrontiers.TR19.Rigidity.Planes

/-! Restrict a two-slice pencil to an isotropic hyperplane in its input. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open StructureCompetition.BinaryMode TensorFrontiers.TR19.Pencil Module
open scoped RealInnerProductSpace Matrix Classical

namespace TensorFrontiers.TR19.Five


open Rigidity

variable {k p : ℕ}

def omitAxis (u : Vec k) : Vec k →ₗ[ℝ] Vec k where
  toFun x := x - ⟪x,u⟫ • u
  map_add' := by
    intro x y
    simp only [inner_add_left,add_smul]
    abel
  map_smul' := by
    intro a x
    simp [real_inner_smul_left, smul_sub,smul_smul]

theorem omit_axis_orth {u : Vec k} (hu : ‖u‖ = 1) (x : Vec k) :
    ⟪omitAxis u x, u⟫ = 0 := by
  change ⟪x - ⟪x,u⟫ • u, u⟫ = 0
  simp [inner_sub_left, real_inner_smul_left,  hu]

theorem omit_axis_sq {u : Vec k} (hu : ‖u‖ = 1) (x : Vec k) :
    ‖omitAxis u x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  change ‖x - ⟪x,u⟫ • u‖ ^ 2 ≤ _
  rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,hu,mul_one,Real.norm_eq_abs,sq_abs]
  nlinarith only [sq_nonneg ⟪x,u⟫]

theorem omit_axis_total {u : Vec 5} (hu : ‖u‖ = 1)
    (b : OrthonormalBasis (Fin 5) ℝ (Vec 5)) (he : b 0 = u)
    (A : Vec 5 →ₗ[ℝ] Vec p) :
    (∑ i, ‖A (b i)‖ ^ 2) =
    ‖A u‖ ^ 2 + ∑ i, ‖(A.comp (omitAxis u)) (b i)‖ ^ 2 := by
  have hz : omitAxis u u = 0 := by
    simp [omitAxis,hu]
  have hk (i : Fin 4) : omitAxis u (b i.succ) = b i.succ := by
    have hh : ⟪b i.succ,u⟫ = 0 := he ▸ b.orthonormal.2 (Fin.succ_ne_zero i)
    simp [omitAxis,hh]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ (f := fun i => ‖(A.comp (omitAxis u)) (b i)‖ ^ 2)]
  simp [he,hz,hk]

def Isotropic (A B : Vec 5 →ₗ[ℝ] Vec p) (u : Vec 5) : Prop :=
  ∀ x y, ⟪x,u⟫ = 0 → ⟪y,u⟫ = 0 → ⟪A x,B y⟫ = ⟪B x,A y⟫

theorem pencil_hyperplane {A B : Vec 5 →ₗ[ℝ] Vec p} (h : PencilBound A B)
    {u : Vec 5} (hu : ‖u‖ = 1) (he : Isotropic A B u)
    (b : OrthonormalBasis (Fin 5) ℝ (Vec 5)) (hb : b 0 = u) :
    (∑ i, ‖A (b i)‖ ^ 2) + (∑ i, ‖B (b i)‖ ^ 2) ≤ (p : ℝ) + 2 := by
  have hh : PencilBound (A.comp (omitAxis u)) (B.comp (omitAxis u)) := by
    intro a c x
    exact (h a c (omitAxis u x)).trans
      (mul_le_mul_of_nonneg_left (omit_axis_sq hu x) (by positivity))
  have hsum := compatible_weight b hh (fun x y =>
    he _ _ (omit_axis_orth hu x) (omit_axis_orth hu y))
  rw [Finset.sum_add_distrib,finrank_vec] at hsum
  have ha : ‖A u‖ ^ 2 ≤ 1 := by simpa [hu] using h 1 0 u
  have hc : ‖B u‖ ^ 2 ≤ 1 := by simpa [hu] using h 0 1 u
  rw [omit_axis_total hu b hb A,omit_axis_total hu b hb B]
  linarith only [hsum,ha,hc]

theorem mat_energy (B : Matrix (Fin 5) (Fin 5) ℝ)
    (b : OrthonormalBasis (Fin 5) ℝ (Vec 5)) :
    matSq B = ∑ i, ‖act B (b i)‖ ^ 2 := by
  have h := (energy_basis (act B).toContinuousLinearMap (standard 5)).symm.trans
    (energy_basis (act B).toContinuousLinearMap b)
  change (∑ i, ‖act B (standard 5 i)‖ ^ 2) = ∑ i, ‖act B (b i)‖ ^ 2 at h
  simpa only [act_sq,matSq] using h

theorem pair_bound {A B : Matrix (Fin 5) (Fin 5) ℝ} (h : PencilBound (act A) (act B))
    {u : Vec 5} (hu : ‖u‖ = 1) (he : Isotropic (act A) (act B) u) :
    matSq A + matSq B ≤ 7 := by
  obtain ⟨b,hb⟩ := basis_at (finrank_vec 5) 0 hu
  rw [mat_energy A b,mat_energy B b]
  exact (pencil_hyperplane h hu he b hb).trans (by norm_num)

end TensorFrontiers.TR19.Five
