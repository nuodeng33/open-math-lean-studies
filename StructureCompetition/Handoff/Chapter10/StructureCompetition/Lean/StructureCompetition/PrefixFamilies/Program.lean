module

public import StructureCompetition.PrefixFamilies.Space

/-! PREFIX-CONTACT. The prescribed space is realized exactly by four products. -/
@[expose] public section
namespace StructureCompetition.PrefixFamilies
open Polynomial PencilSelection
open scoped Polynomial
noncomputable section

variable (θ : Parameters)

theorem program_pair : Program initial 2 (pair θ) := by
  have sq : (X^2 : ℝ[X]) ∈ first := new_mem _ _
  have e : A θ = X^2*(X^2+C θ.u*X) := by unfold A;ring
  rw [pair,e]
  exact program_first.gate sq (first.add_mem sq (mul_C_mem _ (old_mem initial_X)))

theorem program_triple : Program initial 3 (triple θ) := by
  have sq : (X^2 : ℝ[X]) ∈ pair θ := old_mem (new_mem _ _)
  have e : B θ - X*(A θ+C (θ.v+θ.u^2)*X^2) = -(C θ.u*A θ) := by
    simp only [B,A,map_add,map_pow]
    ring
  have h := (pair θ).neg_mem (mul_C_mem θ.u (A_pair θ))
  rw [← e] at h
  rw [triple,augment_eq h]
  exact (program_pair θ).gate (old_mem (old_mem initial_X))
    ((pair θ).add_mem (A_pair θ) (mul_C_mem _ sq))

theorem program_space : Program initial 4 (space θ) := by
  have sq : (X^2 : ℝ[X]) ∈ triple θ := old_mem (old_mem (new_mem _ _))
  have e : S θ - X*(B θ+C (θ.w+θ.u*θ.v)*X^2) = -(C θ.v*A θ) := by
    simp only [S,B,A,map_add,map_mul]
    ring
  have h := (triple θ).neg_mem (mul_C_mem θ.v (old_mem (A_pair θ)))
  rw [← e] at h
  rw [← full_space,fourth,augment_eq h]
  exact (program_triple θ).gate (old_mem (old_mem (old_mem initial_X)))
    ((triple θ).add_mem (B_triple θ) (mul_C_mem _ sq))

end
end StructureCompetition.PrefixFamilies
