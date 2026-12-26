module

public import RankCompetition.NR01.TransferSignField
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-! The signed linear system is solvable for every sign pattern,
including patterns for which elimination by inversion is singular. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical InnerProductSpace

namespace RankCompetition.NR01.Transfer.Feedback

variable {r : ℕ} (R : Mirror r) (A : Finset (Fin r))

lemma flip_zero : flip A 0 = 0 := by ext;simp [flip]

lemma flip_plus (x y : Fin r → ℝ) : flip A (x+y) = flip A x + flip A y := by
  ext i
  by_cases h : i ∈ A <;> simp [flip,h,add_comm]

lemma flip_scale (x : Fin r → ℝ) (c : ℝ) : flip A (c • x) = c • flip A x := by
  ext i
  by_cases h : i ∈ A <;> simp [flip,h]

lemma flip_twice (x : Fin r → ℝ) : flip A (flip A x) = x := by
  ext i
  by_cases h : i ∈ A <;> simp [flip,h]

lemma pack_zero : pack (0 : Fin r → ℝ) 0 0 0 = 0 := by
  ext i
  cases i with
  | inl => rfl
  | inr i => fin_cases i <;> rfl

lemma split (y : Space r) : ∃ x h u v, y = pack x h u v := by
  refine ⟨fun i => y (.inl i), y (.inr 0), y (.inr 1), y (.inr 2),?_⟩
  ext i
  cases i with
  | inl => rfl
  | inr i => fin_cases i <;> rfl

def mismatch : Submodule ℝ (Space r) where
  carrier := {y | ∃ z h u v, y = pack (flip A z) h u v - R.map (pack z 0 0 0)}
  zero_mem' := ⟨0,0,0,0,by rw [flip_zero,pack_zero,map_zero,sub_zero]⟩
  add_mem' := by
    rintro _ _ ⟨x,h,u,v,rfl⟩ ⟨y,k,a,b,rfl⟩
    refine ⟨x+y,h+k,u+a,v+b,?_⟩
    rw [flip_plus,← pack_sum,show pack (x+y) 0 0 0 = pack x 0 0 0 + pack y 0 0 0 by
      rw [pack_sum,zero_add],map_add]
    abel
  smul_mem' := by
    rintro c _ ⟨x,h,u,v,rfl⟩
    refine ⟨c • x,c*h,c*u,c*v,?_⟩
    rw [flip_scale,← pack_scale,smul_sub,← map_smul,pack_scale x,mul_zero]

lemma flip_norm (z : Fin r → ℝ) :
    ⟪pack (flip A z) 0 0 0,pack (flip A z) 0 0 0⟫_ℝ =
    ⟪pack z 0 0 0,pack z 0 0 0⟫_ℝ := by
  have he (i) : flip A z i * flip A z i = z i * z i := by
    unfold flip;split <;> ring
  rw [pack_inner,pack_inner,sum_congr rfl (fun i _ => he i)]

lemma perpendicular {y : Space r} (hy : y ∈ (mismatch R A)ᗮ) :
    ∃ z, y = R.map (pack z 0 0 0) := by
  obtain ⟨x,h,u,v,rfl⟩ := split y
  have ht := (Submodule.mem_orthogonal _ _).mp hy
  have hl := ht (pack 0 h u v) ⟨0,h,u,v,by rw [flip_zero,pack_zero,map_zero,sub_zero]⟩
  rw [pack_inner] at hl
  simp only [Pi.zero_apply,zero_mul,sum_const_zero,zero_add] at hl
  have hh : h = 0 := by nlinarith [sq_nonneg u,sq_nonneg v]
  have hu : u = 0 := by nlinarith [sq_nonneg h,sq_nonneg v]
  have hv : v = 0 := by nlinarith [sq_nonneg h,sq_nonneg u]
  subst h u v
  let X := pack x 0 0 0
  let Z := pack (flip A x) 0 0 0
  have hz := ht (X - R.map Z) ⟨flip A x,0,0,0,by rw [flip_twice]⟩
  have he : ⟪R.map Z,R.map Z⟫_ℝ = ⟪X,X⟫_ℝ :=
    (R.map.inner_map_map Z Z).trans (flip_norm A x)
  change ⟪X - R.map Z,X⟫_ℝ = 0 at hz
  have h₀ : ⟪X - R.map Z,X - R.map Z⟫_ℝ = 0 := by
    rw [inner_sub_left,inner_sub_right,inner_sub_right,real_inner_comm X (R.map Z),he]
    rw [inner_sub_left,real_inner_comm X (R.map Z)] at hz
    linarith
  exact ⟨flip A x,sub_eq_zero.mp (inner_self_eq_zero.mp h₀)⟩

theorem signed_exists (R : Mirror r) (A : Finset (Fin r)) : ∃ h u v, LinearOut R A h u v := by
  have hu : R.map (pack 0 1 0 0) ∈ mismatch R A := by
    rw [← Submodule.orthogonal_orthogonal (mismatch R A),Submodule.mem_orthogonal]
    intro y hy
    obtain ⟨z,rfl⟩ := perpendicular R A hy
    rw [R.map.inner_map_map,pack_inner]
    simp
  obtain ⟨z,h,u,v,hz⟩ := hu
  refine ⟨h,u,v,z,?_⟩
  have he := eq_sub_iff_add_eq.mp hz
  rw [← map_add,pack_sum,zero_add,add_zero,zero_add] at he
  exact he

end RankCompetition.NR01.Transfer.Feedback
