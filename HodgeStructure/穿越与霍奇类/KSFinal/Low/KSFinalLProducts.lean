import KSFinalLRestore

namespace KSFinal
noncomputable section
namespace Low
open KSFull KSFinal.Actual KSFinal.Quartic KSFinal.Budget Forms KSClifford KSClifford.System

variable {d : ℚ} {I : Type} {K : I → IntermediateField ℚ ℝ}
local instance : Invertible (2:ℚ) := invertibleOfNonzero (by norm_num)



def outer (A B : QMat) : Packet := fun i j k l => A i j * B k l

theorem crossed_products (A B : QMat) :
    product A B = alternated (outer A B + rev (outer A B)) := by
  funext i j k l
  simp only [product,halfWedge,alt_val,outer,rev_val,Pi.add_apply,Pi.sub_apply,Matrix.add_apply]
  ring

theorem expand_table (X : QMat) :
    (∑ i, ∑ j, X i j • Matrix.single i j (1:ℚ)) = X := by
  ext a b
  simp only [Matrix.sum_apply,Matrix.smul_apply,Matrix.single_apply,smul_eq_mul,
    mul_ite,mul_one,mul_zero,ite_and]
  simp

theorem projection (D : Submodule ℚ QMat) :
    ∃ W : Module.End ℚ QMat, (∀ z, W z ∈ D) ∧ (∀ z∈D, W z=z) := by
  obtain ⟨R,hR⟩ := D.subtype.exists_leftInverse_of_injective D.ker_subtype
  refine ⟨D.subtype.comp R,fun z => (R z).property,fun z hz => ?_⟩
  have h := DFunLike.congr_fun hR (⟨z,hz⟩ : D)
  exact congrArg D.subtype h

variable {p : Packet}

theorem pair_factor (D : Submodule ℚ QMat) (hs : symmetric p)
    (hd : ∀ k l, slab k l p∈D) :
    ∃ U : Ix → Ix → QMat, (∀ i j, U i j ∈ D) ∧
      p=∑ i, ∑ j, outer (U i j) (slab i j p) := by
  obtain ⟨W,hW,hW'⟩ := projection D
  refine ⟨fun i j => W (Matrix.single i j 1),fun i j => hW _,?_⟩
  funext a b c e
  have h : (∑ i, ∑ j, p i j c e • W (Matrix.single i j 1)) = slab c e p := by
    have he := congrArg W (expand_table (slab c e p))
    simp only [map_sum,map_smul,slab_val,hW' _ (hd c e)] at he
    exact he
  have hsym (i j) : p c e i j = p i j c e :=
    congrArg (fun t : Packet => t i j c e) hs
  have he := congrArg (fun X : QMat => X a b) h
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,slab_val] at he
  simp only [Finset.sum_apply,outer,slab_val,hsym]
  conv_rhs =>
    enter [2,i,2,j]
    rw [mul_comm]
  exact he.symm

theorem factor_mem (D : Submodule ℚ QMat) (hs : symmetric p)
    (hd : ∀ k l, slab k l p∈D) (F : FamilyData K d)
    (hF : ∀ z∈D, ∀ i, typeTwo d (F.x i) (F.y i) z) :
    alternated p∈F.products := by
  obtain ⟨U,hU,hp⟩ := pair_factor D hs hd
  have hh : (2:ℚ) • alternated p = ∑ i, ∑ j, product (U i j) (slab i j p) := by
    rw [two_smul,← map_add]
    have he : p+p=p+rev p := by rw [show rev p=p from hs]
    rw [he]
    conv_lhs =>
      rw [hp]
    simp only [map_sum,← Finset.sum_add_distrib,crossed_products,map_add]
  rw [← inv_smul_smul₀ (by norm_num : (2:ℚ)≠0) (alternated p)]
  apply F.products.smul_mem
  rw [hh]
  apply Submodule.sum_mem
  intro i _
  apply Submodule.sum_mem
  intro j _
  exact Submodule.subset_span ⟨U i j,slab i j p,hF _ (hU _ _),hF _ (hd _ _),rfl⟩

def common (F : FamilyData K d) : Submodule ℚ QMat where
  carrier := {A | ∀ i, typeTwo d (F.x i) (F.y i) A}
  zero_mem' i := by simp [typeTwo,D₂]
  add_mem' := fun ha hb i => two_add _ _ (ha i) (hb i)
  smul_mem' := fun t _ ha i => type_scale (ha i) t

theorem double_recovery (F : FamilyData K d) {δ : ℚ} {L : QMat} (hL : L*L=δ • (1:QMat))
    (hδ : δ≠0) (hs : symmetric p) (hl : fixed L p) (ha : alternating p)
    (ht : ∀ k l i, typeTwo d (F.x i) (F.y i) (slab k l (double L p))) :
    p∈F.products := by
  have hh := factor_mem (common F) (double_symmetric hs hl) ht F (fun _ h => h)
  rw [restore hs hl ha hL] at hh
  rw [← inv_smul_smul₀ (mul_ne_zero (by norm_num : (4:ℚ)≠0) hδ) p]
  exact F.products.smul_mem _ hh

end Low
end
end KSFinal
