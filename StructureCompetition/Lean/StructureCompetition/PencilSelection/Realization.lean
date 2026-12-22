module

public import StructureCompetition.PencilSelection.Chart

/-!
# Obtaining the chart from actual weak factors

PENCIL-44.md §§1 and 3 and PENCIL-SELECTION.md §1.
The nonzero residual guarantees the needed product-space coordinates.
The unit H coefficient in the cross term is forced by monicity of G.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

variable (P : Prefix) {F G : ℝ[X]}

theorem head_refine {A B : ℝ[X]} (ha : A ∈ P.U) (hb : B ∈ P.U*P.U) :
    ∃ Y M, P.T*A+B-(P.T*P.operand Y+P.rows M) ∈ P.V := by
  obtain ⟨Y,c,rfl⟩ := operand_decompose P ha
  obtain ⟨M,hm⟩ := U_square_rows P hb
  refine ⟨Y,M,?_⟩
  rw [show P.T*(P.operand Y+C c)+B-(P.T*P.operand Y+P.rows M) =
    C c*P.T+(B-P.rows M) by ring]
  exact P.V.add_mem (mul_C_mem _ (T_mem P)) hm

theorem head_cross {A B : ℝ[X]} (ha : A ∈ P.U) (hb : B ∈ P.U*P.U)
    (hg : P.T*A+B=G) (hm : G.Monic) (hd : G.natDegree=20) :
    ∃ Z N, Z.a = 1 ∧ G-(P.T*P.operand Z+P.rows N) ∈ P.V := by
  obtain ⟨Z,c,rfl⟩ := operand_decompose P ha
  obtain ⟨N,hn⟩ := U_square_rows P hb
  refine ⟨Z,N,?_,?_⟩
  · let D := C Z.b*P.L+C Z.c*X^2+C Z.d*X+C c
    have hc : C c ∈ early := by simpa using mul_C_mem c early_one
    have he : D ∈ early := early.add_mem (early.add_mem (early.add_mem
      (mul_C_mem _ (L_mem P)) (mul_C_mem _ early_X2)) (mul_C_mem _ early_X)) hc
    have hx : (P.T*D+B).natDegree < 20 := by
      exact ((natDegree_add_le _ _).trans (max_le
        (natDegree_mul_le.trans (Nat.add_le_add (degree_T P).le
          (program_degree program_early D he))) (square_bound (bounded_U P) _ hb))).trans_lt
            (by decide)
    have hy : (P.T*P.H).coeff 20 = 1 := by
      rw [show 20 = P.T.natDegree+P.H.natDegree by rw [degree_T,degree_H],
        coeff_mul_degree_add_degree,(monic_T P).leadingCoeff,(monic_H P).leadingCoeff,one_mul]
    have hz := hm.coeff_natDegree
    rw [hd,← hg,show P.T*(P.operand Z+C c)+B = C Z.a*(P.T*P.H)+(P.T*D+B) by
      unfold Prefix.operand D; ring,coeff_add,coeff_C_mul,hy,coeff_eq_zero_of_natDegree_lt hx,
      add_zero,mul_one] at hz
    exact hz
  rw [← hg,show P.T*(P.operand Z+C c)+B-(P.T*P.operand Z+P.rows N) =
    C c*P.T+(B-P.rows N) by ring]
  exact P.V.add_mem (mul_C_mem _ (T_mem P)) hn

theorem model_realizes {Y Z : Quad} {M N : Rows} (hz : Z.a=1)
    (hf : F-(P.T^2+P.T*P.operand Y+P.rows M) ∈ P.V)
    (hg : G-(P.T*P.operand Z+P.rows N) ∈ P.V) :
    Realizes P F G (modelChart P Y Z M N) := by
  intro t
  let S := P.operand Y+C t*P.operand Z
  let D := C (1/2:ℝ)*S
  have hs : S ∈ P.U := P.U.add_mem (operand_mem P _) (mul_C_mem _ (operand_mem P _))
  have hd : D ∈ P.U := mul_C_mem _ hs
  have h₂ : 2*D=S := half_mul S
  have he : S^2 - 4*(P.rows M+C t*P.rows N) - P.rows ((modelChart P Y Z M N).fiber P t).rows
      ∈ P.V := by
    rw [model_fiber P Y Z M N hz]
    have hyz := mul_C_mem (2*t) (polar_mem P Y Z)
    have hzz := mul_C_mem (t^2) (polar_mem P Z Z)
    convert P.V.add_mem (P.V.add_mem (polar_mem P Y Y) hyz) hzz using 1
    unfold S
    rw [map_mul,map_ofNat,map_pow]
    ring
  have hv := mul_C_mem 4 (P.V.add_mem hf (mul_C_mem t hg))
  rw [map_ofNat] at hv
  refine ⟨D,hd,?_⟩
  convert P.V.sub_mem he hv using 1
  rw [show 4*(P.T+D)^2 = 4*P.T^2+4*P.T*(2*D)+(2*D)^2 by ring,h₂]
  unfold S
  ring

theorem chart_exists (hf : F ∈ P.V*P.V) (hg : G ∈ P.V*P.V)
    (hm : F.Monic) (hn : G.Monic) (hd : F.natDegree=24) (he : G.natDegree=20) :
    ∃ D, Realizes P F G D := by
  obtain ⟨A,hA,B,hB,ha⟩ := head_24 P hf hm hd
  obtain ⟨Y,M,hy⟩ := head_refine P hA hB
  obtain ⟨R,hR,L,hL,hr⟩ := head_below_24 P hg (by rw [he]; decide)
  obtain ⟨Z,N,hz,hg'⟩ := head_cross P hR hL hr hn he
  refine ⟨_,model_realizes P (Y := Y) (M := M) hz ?_ hg'⟩
  rw [← ha,add_assoc,add_assoc (P.T^2),add_sub_add_left_eq_sub]
  exact hy

end
end StructureCompetition.PencilSelection
