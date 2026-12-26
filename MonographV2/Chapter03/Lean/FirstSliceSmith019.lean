import FirstSliceGCD019
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! Exact elimination of a parameter in a family of linear systems.
Use a Smith basis for the column module over K[d]. For the finitely
many basis coordinates in the image, all fibres are solvable precisely
when zeros of the diagonal polynomial are zeros of the target.
In the complementary coordinates, the target must vanish identically. -/
namespace MultiplicationBudget.BReflection.TransferWide.System019.Cut.Slice
noncomputable section
open scoped Polynomial
open Module
set_option maxHeartbeats 2100000

namespace Smith
variable {K : Type} [Field K] {I J : Type} [Fintype I]

theorem coordinates (b : Basis I K[X] (I → K[X])) (u v : I → K[X]) (d : K) :
    (∀ i, ev d (u i)=ev d (v i)) ↔
    ∀ i, ev d (b.repr u i)=ev d (b.repr v i) := by
  have change_basis (c e : Basis I K[X] (I → K[X]))
      (h : ∀ i, ev d (c.repr u i)=ev d (c.repr v i)) (i : I) :
      ev d (e.repr u i)=ev d (e.repr v i) := by
    rw [← e.sum_repr_mul_repr c u i,← e.sum_repr_mul_repr c v i,map_sum,map_sum]
    exact Finset.sum_congr rfl (fun j _ => by rw [map_mul,map_mul,h])
  let st := Pi.basisFun K[X] I
  have e : (∀ i, ev d (u i)=ev d (v i)) ↔
      ∀ i, ev d (st.repr u i)=ev d (st.repr v i) := by
    simp only [st,Pi.basisFun_repr]
  rw [e]
  exact ⟨change_basis st b,change_basis b st⟩

variable {N : Submodule K[X] (I → K[X])} {n : ℕ}
  (b : Basis.SmithNormalForm N I n) (t : I → K[X])

def fibre (d : K) := ∃ m : N, ∀ i, ev d (m.val i)=ev d (t i)

def test :=
  (∀ j, b.a j ∣ (b.bM.repr t (b.f j)) ^ ((b.a j).natDegree+1)) ∧
  ∀ i, i ∉ Set.range b.f → b.bM.repr t i=0

omit [Fintype I] in
theorem diagonal (m : N) (j : Fin n) :
    b.bM.repr m.val (b.f j) = b.a j*b.bN.repr m j := by
  rw [b.repr_apply_embedding_eq_repr_smul m,map_smul,smul_apply,smul_eq_mul]

theorem pointwise (d : K) :
    fibre (N:=N) t d ↔
    (∀ j, ev d (b.a j)=0 → ev d (b.bM.repr t (b.f j))=0) ∧
    (∀ i, i ∉ Set.range b.f → ev d (b.bM.repr t i)=0) := by
  constructor
  · rintro ⟨m,hm⟩
    have h := (coordinates b.bM _ _ _).mp hm
    constructor
    · intro j hj
      rw [← h, diagonal b m j,map_mul,hj,zero_mul]
    · intro i hi
      rw [← h,b.repr_eq_zero_of_notMem_range m hi,map_zero]
  · rintro ⟨h₁,h₂⟩
    let c : Fin n → K[X] := fun j =>
      Polynomial.C (ev d (b.bM.repr t (b.f j))/ev d (b.a j))
    let m : N := b.bN.equivFun.symm c
    have hc (j : Fin n) : b.bN.repr m j = c j := by
      have e : b.bN.equivFun m = c := LinearEquiv.apply_symm_apply _ _
      rw [Basis.equivFun_apply] at e
      exact congrFun e j
    refine ⟨m,(coordinates b.bM _ _ _).mpr ?_⟩
    intro i
    by_cases hi : i ∈ Set.range b.f
    · obtain ⟨j,rfl⟩ := hi
      rw [diagonal b m j,map_mul,hc]
      unfold c
      rw [ev_const]
      by_cases hj : ev d (b.a j)=0
      · rw [h₁ j hj,hj,zero_mul]
      · exact mul_div_cancel₀ _ hj
    · rw [h₂ i hi,b.repr_eq_zero_of_notMem_range m hi,map_zero]

theorem all_fibres [IsAlgClosed K] :
    (∀ d, fibre (N:=N) t d) ↔ test b t := by
  constructor
  · intro h
    refine ⟨fun j => (root_inclusion _ _).mp ?_,?_⟩
    · exact fun d => ((pointwise b t d).mp (h d)).1 j
    intro i hi
    apply Polynomial.funext
    intro d
    rw [Polynomial.eval_zero]
    exact ((pointwise b t d).mp (h d)).2 i hi
  · rintro ⟨h₁,h₂⟩ d
    apply (pointwise b t d).mpr
    refine ⟨fun j => (root_inclusion _ _).mpr (h₁ j) d,?_⟩
    intro i hi
    rw [h₂ i hi,map_zero]

variable [Fintype J] (M : Matrix I J K[X])

def diagonalTest :=
  test (M.mulVecLin.range.smithNormalForm (Pi.basisFun K[X] I)).2 t

omit [Fintype I] in
theorem specialization (d : K) :
    fibre (N:=M.mulVecLin.range) t d ↔
      ∃ v : J → K, (M.map (ev d)).mulVec v=ev d ∘ t := by
  constructor
  · rintro ⟨⟨y,u,hu⟩,h⟩
    change M.mulVec u=y at hu
    change ∀ i, ev d (y i)=ev d (t i) at h
    refine ⟨ev d ∘ u,?_⟩
    funext i
    rw [← RingHom.map_mulVec,hu]
    exact h i
  · rintro ⟨v,h⟩
    let u : J → K[X] := fun j => Polynomial.C (v j)
    have hu : ev d ∘ u=v := funext (fun j => ev_const d (v j))
    refine ⟨⟨M.mulVec u,u,rfl⟩,?_⟩
    intro i
    change ev d (M.mulVec u i)=_
    rw [RingHom.map_mulVec,hu]
    exact congrFun h i

theorem criterion [IsAlgClosed K] :
    (∀ d, ∃ v : J → K, (M.map (ev d)).mulVec v=ev d ∘ t) ↔ diagonalTest t M := by
  simp_rw [←specialization]
  exact all_fibres _ _

#print axioms coordinates
#print axioms pointwise
#print axioms all_fibres
#print axioms specialization
#print axioms criterion
end Smith
end
end MultiplicationBudget.BReflection.TransferWide.System019.Cut.Slice
