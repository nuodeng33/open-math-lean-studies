module

public import StructureCompetition.PencilSelection.Coordinates
public import Mathlib.Algebra.Algebra.Operations

/-!
# The full product spaces and a monic head

ONE-DIRECTION-SHARED.md, opening and PARALLEL-REPAIR.md §2.
Here U * U and V * V are spans of products, not sets of products.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module
open scoped Polynomial
noncomputable section

theorem square_bound {V : Reg} {n : ℕ} (h : bounded V n) : bounded (V*V) (n+n) := by
  intro p hp
  refine Submodule.mul_induction_on hp (fun f hf g hg =>
    natDegree_mul_le.trans (Nat.add_le_add (h _ hf) (h _ hg))) ?_
  exact fun x y hx hy => (natDegree_add_le _ _).trans (max_le hx hy)

theorem within_square {V : Reg} (h : (1:ℝ[X]) ∈ V) : V ≤ V*V := by
  intro x hx
  simpa using mul_mem_mul hx h

variable (P : Prefix)

theorem U_square_rows {p : ℝ[X]} (hp : p ∈ P.U * P.U) :
    ∃ K, p - P.rows K ∈ P.V := by
  refine Submodule.mul_induction_on hp (fun _ hf _ hg => product_rows P hf hg) ?_
  intro x y hx hy
  obtain ⟨A,hA⟩ := hx
  obtain ⟨B,hB⟩ := hy
  let K : Rows := ⟨A.p+B.p,A.i+B.i,A.j+B.j,A.x+B.x,A.y+B.y,A.z+B.z⟩
  have hk : P.rows K = P.rows A + P.rows B := by
    simp only [K,Prefix.rows,Prefix.low,map_add]
    ring
  exact ⟨K,by rw [hk,add_sub_add_comm]; exact P.V.add_mem hA hB⟩

theorem U_square_single (hh : P.h ≠ 0) {p : ℝ[X]} (hp : p ∈ P.U * P.U) :
    ∃ f ∈ P.U, ∃ g ∈ P.U, p - f*g ∈ P.V := by
  obtain ⟨K,hK⟩ := U_square_rows P hp
  obtain ⟨f,hf,g,hg,he⟩ := rows_single P hh K
  refine ⟨f,hf,g,hg,?_⟩
  simpa only [sub_add_sub_cancel] using P.V.add_mem hK he

theorem V_le_U_square : P.V ≤ P.U * P.U :=
  augment_le (within_square (early_le_U P early_one))
    (mul_mem_mul (H_mem P) (early_le_U P (L_mem P)))

theorem V_le_V_square : P.V ≤ P.V * P.V := within_square (early_le_V P early_one)

theorem U_square_le_V_square : P.U * P.U ≤ P.V * P.V :=
  mul_le.mpr fun _ hf _ hg => mul_mem_mul (U_le_V P hf) (U_le_V P hg)

theorem V_square_decompose {p : ℝ[X]} (hp : p ∈ P.V * P.V) :
    ∃ a : ℝ, ∃ A ∈ P.U, ∃ B ∈ P.U * P.U,
      C a * P.T^2 + P.T * A + B = p := by
  refine Submodule.mul_induction_on hp ?_ ?_
  · intro x hx y hy
    obtain ⟨f,hf,a,rfl⟩ := mem_augment.mp hx
    obtain ⟨g,hg,b,rfl⟩ := mem_augment.mp hy
    refine ⟨a*b,C a * g + C b * f,P.U.add_mem (mul_C_mem _ hg) (mul_C_mem _ hf),
      f*g,mul_mem_mul hf hg,?_⟩
    simp only [smul_eq_C_mul,map_mul]
    ring
  · intro x y hx hy
    obtain ⟨a,A,hA,B,hB,rfl⟩ := hx
    obtain ⟨b,D,hD,E,hE,rfl⟩ := hy
    refine ⟨a+b,A+D,P.U.add_mem hA hD,B+E,(P.U*P.U).add_mem hB hE,?_⟩
    rw [map_add]
    ring

theorem V_square_head {p : ℝ[X]} (hp : p ∈ P.V * P.V) :
    ∃ A ∈ P.U, ∃ B ∈ P.U * P.U,
      C (p.coeff 24) * P.T^2 + P.T * A + B = p := by
  obtain ⟨a,A,hA,B,hB,he⟩ := V_square_decompose P hp
  have ht : (P.T^2).coeff 24 = 1 := by
    rw [pow_two,show 24 = P.T.natDegree+P.T.natDegree by rw [degree_T],
      coeff_mul_degree_add_degree,(monic_T P).leadingCoeff,one_mul]
  have hb : B.natDegree < 24 :=
    (square_bound (bounded_U P) _ hB).trans_lt (by decide)
  have ha : (P.T*A).natDegree < 24 :=
    (natDegree_mul_le.trans (Nat.add_le_add (degree_T P).le (bounded_U P _ hA))).trans_lt
      (by decide)
  have hh : p.coeff 24 = a := by
    rw [← he,coeff_add,coeff_add,coeff_C_mul,ht,coeff_eq_zero_of_natDegree_lt hb,
      coeff_eq_zero_of_natDegree_lt ha,mul_one,add_zero,add_zero]
  exact ⟨A,hA,B,hB,by rw [hh,he]⟩

theorem head_24 {F : ℝ[X]} (hf : F ∈ P.V * P.V) (hm : F.Monic) (hd : F.natDegree = 24) :
    ∃ A ∈ P.U, ∃ B ∈ P.U * P.U, P.T^2 + P.T*A + B = F := by
  obtain ⟨A,hA,B,hB,he⟩ := V_square_head P hf
  rw [← hd,hm.coeff_natDegree,map_one,one_mul] at he
  exact ⟨A,hA,B,hB,he⟩

theorem head_below_24 {G : ℝ[X]} (hg : G ∈ P.V * P.V) (hd : G.natDegree < 24) :
    ∃ A ∈ P.U, ∃ B ∈ P.U * P.U, P.T*A + B = G := by
  obtain ⟨A,hA,B,hB,he⟩ := V_square_head P hg
  rw [coeff_eq_zero_of_natDegree_lt hd,map_zero,zero_mul,zero_add] at he
  exact ⟨A,hA,B,hB,he⟩

end
end StructureCompetition.PencilSelection
