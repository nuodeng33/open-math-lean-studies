module

public import StructureCompetition.PencilSelection.Low
public import StructureCompetition.PencilSelection.Polar

/-!
# The six product coordinates modulo the prefix

PENCIL-44.md §1 and PARALLEL-REPAIR.md §1. Everything is an
identity of ordinary polynomials plus an explicitly available old
readout. The nonzero residual is only used for surjectivity.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module
open scoped Polynomial
noncomputable section

def Prefix.u (P : Prefix) := P.h6 - 2*P.d
def Prefix.v (P : Prefix) := P.h5 - 2*P.e
def Prefix.h (P : Prefix) := P.h3 - 2*P.d*P.e - P.u*P.e - P.v*P.d

def Prefix.operand (P : Prefix) (A : Quad) : ℝ[X] :=
  C A.a * P.H + C A.b * P.L + C A.c * X^2 + C A.d * X

def Prefix.rows (P : Prefix) (K : Rows) : ℝ[X] :=
  C K.p * P.H^2 + C K.i * (P.H * X^2) + C K.j * (P.H * X) + P.low K.x K.y K.z

def Prefix.reduceL (P : Prefix) : ℝ[X] :=
  P.L^2 + P.low P.u P.v P.h

variable (P : Prefix)

theorem operand_mem (A : Quad) : P.operand A ∈ P.U :=
  P.U.add_mem (P.U.add_mem (P.U.add_mem (mul_C_mem _ (H_mem P))
    (mul_C_mem _ (early_le_U P (L_mem P)))) (mul_C_mem _ (early_le_U P early_X2)))
      (mul_C_mem _ (early_le_U P early_X))

theorem operand_decompose {f : ℝ[X]} (hf : f ∈ P.U) :
    ∃ A : Quad, ∃ c : ℝ, P.operand A + C c = f := by
  obtain ⟨g,hg,a,rfl⟩ := mem_augment.mp hf
  obtain ⟨g₁,hg₁,b,rfl⟩ := mem_augment.mp hg
  obtain ⟨g₂,hg₂,c,rfl⟩ := mem_augment.mp hg₁
  obtain ⟨g₃,hg₃,d,rfl⟩ := mem_augment.mp hg₂
  obtain ⟨t,rfl⟩ := mem_span_singleton.mp hg₃
  refine ⟨⟨a,b,c-b*P.d,d-b*P.e⟩,t,?_⟩
  simp only [Prefix.operand,Prefix.L,quartic,smul_eq_C_mul,map_sub,map_mul]
  ring

theorem L_reduction : P.reduceL ∈ P.U := by
  have he : P.reduceL = P.H +
      C (P.d^2 + P.u*P.d - P.h4) * X^4 +
      C (P.e^2 + P.v*P.e - P.h2) * X^2 - C P.h1 * X := by
    simp only [Prefix.reduceL,Prefix.low,Prefix.H,Prefix.L,Prefix.h,Prefix.u,Prefix.v,
      quartic,map_pow,map_mul,map_add,map_sub,map_ofNat]
    ring
  rw [he]
  exact P.U.sub_mem (P.U.add_mem (P.U.add_mem (H_mem P)
    (mul_C_mem _ (early_le_U P early_X4))) (mul_C_mem _ (early_le_U P early_X2)))
    (mul_C_mem _ (early_le_U P early_X))

theorem polar_identity (A B : Quad) :
    P.operand A * P.operand B - P.rows (polar P.u P.v P.h A B) =
      C (A.a*B.b+A.b*B.a) * P.T + C (A.b*B.b) * P.reduceL +
        C (A.c*B.c) * X^4 + C (A.d*B.d) * X^2 := by
  simp only [Prefix.operand,Prefix.rows,Prefix.T,Prefix.reduceL,Prefix.low,polar,
    map_mul,map_add,map_sub]
  ring

theorem polar_mem (A B : Quad) :
    P.operand A * P.operand B - P.rows (polar P.u P.v P.h A B) ∈ P.V := by
  rw [polar_identity]
  exact P.V.add_mem (P.V.add_mem (P.V.add_mem (mul_C_mem _ (T_mem P))
    (mul_C_mem _ (U_le_V P (L_reduction P)))) (mul_C_mem _ (early_le_V P early_X4)))
    (mul_C_mem _ (early_le_V P early_X2))

theorem rows_single (hh : P.h ≠ 0) (K : Rows) :
    ∃ f ∈ P.U, ∃ g ∈ P.U, P.rows K - f*g ∈ P.V := by
  obtain ⟨A,B,_,rfl⟩ := polar_surjective K P.u P.v P.h hh
  refine ⟨_,operand_mem P A,_,operand_mem P B,?_⟩
  simpa only [neg_sub] using P.V.neg_mem (polar_mem P A B)

theorem product_rows {f g : ℝ[X]} (hf : f ∈ P.U) (hg : g ∈ P.U) :
    ∃ K, f*g - P.rows K ∈ P.V := by
  obtain ⟨A,c,rfl⟩ := operand_decompose P hf
  obtain ⟨B,d,rfl⟩ := operand_decompose P hg
  refine ⟨polar P.u P.v P.h A B,?_⟩
  rw [show (P.operand A + C c)*(P.operand B + C d) =
    P.operand A * P.operand B + C c * (P.operand B + C d) + C d * P.operand A by ring,
    show ∀ a b c d : ℝ[X], a+b+c-d = (a-d)+b+c by intros; ring]
  exact P.V.add_mem (P.V.add_mem (polar_mem P A B) (mul_C_mem _ (U_le_V P hg)))
    (mul_C_mem _ (U_le_V P (operand_mem P A)))

end
end StructureCompetition.PencilSelection
