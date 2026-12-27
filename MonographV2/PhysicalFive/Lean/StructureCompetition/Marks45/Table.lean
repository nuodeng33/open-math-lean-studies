module

public import StructureCompetition.Marks45.Prefix

/-!
# Ordinary multiplication in the scaled quartic basis

NIL-PHYSICAL-44.md (1). The generic calculation records the four
entries A, B, D, μ of U⁴. The physical instance is valid for every
real τ, even at τ = 0 where the slot basis no longer has full rank.
-/

@[expose] public section
namespace StructureCompetition.Marks45
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

structure Table (t U : ℝ[X]) (A B D μ : ℝ) : Prop where
  quartic : t ∈ early
  linear : U ∈ early
  square : U^2 ∈ early
  rule : U^4 = C A*U^2+C B*U+C D+C μ*t

theorem old_const (x : ℝ) : C x ∈ early := by
  simpa only [mul_one] using mul_C_mem x early_one

theorem table_rule (a b c τ : ℝ) :
    Table (X^4+C a*X^2+C b*X+C c) (C τ*X)
      (-a*τ^2) (-b*τ^3) (-c*τ^4) (τ^4) := by
  refine ⟨early.add_mem (early.add_mem (early.add_mem early_X4 (mul_C_mem _ early_X2))
    (mul_C_mem _ early_X)) (old_const _),mul_C_mem _ early_X,?_,?_⟩
  · rw [mul_pow,← map_pow]
    exact mul_C_mem _ early_X2
  simp only [map_mul,map_pow,map_neg]
  ring

variable {t U : ℝ[X]} {A B D μ : ℝ}

theorem Table.power (h : Table t U A B D μ) : U^4 ∈ early := by
  rw [h.rule]
  exact early.add_mem (early.add_mem (early.add_mem
    (mul_C_mem _ h.square) (mul_C_mem _ h.linear)) (old_const _)) (mul_C_mem _ h.quartic)

theorem Table.fifth (h : Table t U A B D μ) :
    U^5 = C A*U^3+C B*U^2+C D*U+C μ*t*U := by
  rw [show U^5=U^4*U by ring,h.rule]
  ring

theorem Table.shift (h : Table t U A B D μ) (x y : ℝ) :
    t+C x*U+C y*U^2 ∈ early :=
  early.add_mem (early.add_mem h.quartic (mul_C_mem _ h.linear)) (mul_C_mem _ h.square)

end
end StructureCompetition.Marks45
