import KSFinalLRational

namespace KSFinal
noncomputable section
namespace Low
open KSFull KSFinal.Actual KSFinal.Quartic KSFinal.Budget Forms KSClifford KSClifford.System

variable {d : ℚ} {I : Type} {K : I → IntermediateField ℚ ℝ}
local instance : Invertible (2:ℚ) := invertibleOfNonzero (by norm_num)



abbrev V4 := Fin 4
abbrev Pair8 := V4 ⊕ V4

structure Block (d : ℚ) where
  x : V4 → Vec8
  nz : ∀ i, B d (x i) (x i)≠0
  off : ∀ i j, i≠j → B d (x i) (x j)=0

namespace Block
variable (U : Block d)

def w (i : V4) := B d (U.x i) (U.x i)
def co : Vec8 →ₗ[ℚ] (V4 → ℚ) := LinearMap.pi fun i => B d (U.x i)
def perp := LinearMap.ker U.co

theorem pairing (i j : V4) : B d (U.x i) (U.x j) = if i=j then U.w i else 0 := by
  by_cases h : i=j
  · subst j; rw [ite_eq_left rfl]; rfl
  rw [ite_eq_right h,U.off i j h]

theorem ker_iff (z : Vec8) : z∈U.perp ↔ ∀ i, B d (U.x i) z=0 :=
  ⟨fun h i => congrFun (LinearMap.mem_ker.mp h) i,fun h => funext h⟩

theorem perp_regular (hd : d≠0) : ((B d).restrict U.perp).SeparatingLeft := by
  intro v h
  apply Subtype.ext
  apply B_separates hd
  intro y
  let a := fun i => B d (U.x i) y / U.w i
  let z := y-∑ i, a i • U.x i
  have hz : z ∈ U.perp := by
    rw [ker_iff]
    intro i
    unfold z
    simp only [map_sub,map_sum,map_smul,U.pairing,smul_eq_mul,mul_ite,mul_zero,
      Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    unfold a
    rw [div_mul_cancel₀ _ (show U.w i≠0 from U.nz i),sub_self]
  have hh : B d v.val z = 0 := h (⟨z,hz⟩ : U.perp)
  have hv (i) : B d v.val (U.x i) = 0 :=
    ((B_symm d).eq _ _).trans ((U.ker_iff v.val).mp v.property i)
  simpa only [z,map_sub,map_sum,map_smul,hv,smul_zero,Finset.sum_const_zero,sub_zero] using hh

theorem perp_dim : 4 ≤ Module.finrank ℚ U.perp := by
  have hf := LinearMap.finrank_range_add_finrank_ker U.co
  have ht := Submodule.finrank_le (LinearMap.range U.co)
  rw [Module.finrank_pi,Fintype.card_fin] at hf
  rw [Module.finrank_pi,Fintype.card_fin] at ht
  unfold perp
  omega

theorem companion (hd : d ≠ 0) : ∃ V : Block d, ∀ i j, B d (U.x i) (V.x j)=0 := by
  obtain ⟨v,hv,hn,ho⟩ := orthogonal_four d U.perp U.perp_dim (U.perp_regular hd)
  exact ⟨⟨v,hn,ho⟩,fun i j => (U.ker_iff _).mp (hv j) i⟩

end Block

structure Adapted (F : FamilyData K d) where
  fixedBlock : Block d
  moving : Block d
  apart : ∀ i j, B d (fixedBlock.x i) (moving.x j)=0
  kernel : ∀ i, fixedBlock.x i ∈ LinearMap.ker F.conditions

theorem adapted_exists [Nonempty I] [FiniteDimensional ℚ (Bundle K)] (hd : 0<d)
    (F : FamilyData K d) (h : Module.finrank ℚ (Bundle K) ≤ 2) : Nonempty (Adapted F) := by
  have hm := F.conditions.finrank_range_add_finrank_ker
  have hh := Submodule.finrank_le (LinearMap.range F.conditions)
  rw [Module.finrank_pi,Fintype.card_fin] at hm
  rw [Module.finrank_prod] at hh
  obtain ⟨v,hv,hn,ho⟩ := orthogonal_four d (LinearMap.ker F.conditions) (by omega)
    (ker_regular hd F)
  let U : Block d := ⟨v,hn,ho⟩
  obtain ⟨V,hV⟩ := U.companion hd.ne'
  exact ⟨⟨U,V,hV,hv⟩⟩

namespace Adapted
variable {F : FamilyData K d} (Q : Adapted F)

def vec : Pair8 → Vec8 := Sum.elim Q.fixedBlock.x Q.moving.x

def w : Pair8 → ℚ := Sum.elim Q.fixedBlock.w Q.moving.w

theorem w_ne (i : Pair8) : Q.w i ≠0 := by
  rcases i with i|i
  exact Q.fixedBlock.nz i
  exact Q.moving.nz i

theorem orthogonal (i j : Pair8) :
    B d (Q.vec i) (Q.vec j)=if i=j then Q.w i else 0 := by
  rcases i with i|i <;> rcases j with j|j
  · simpa only [vec,w,Sum.elim_inl,Sum.inl.injEq] using Q.fixedBlock.pairing i j
  · rw [ite_eq_right (by simp)]
    exact Q.apart i j
  · rw [ite_eq_right (by simp),(B_symm d).eq]
    exact Q.apart j i
  · simpa only [vec,w,Sum.elim_inr,Sum.inr.injEq] using Q.moving.pairing i j

end Adapted

end Low
end
end KSFinal
