import KSFinalPairExpansion

namespace KSFinal
noncomputable section
open Forms KSFull
namespace Actual

local instance : Invertible (2:ℚ) := invertibleOfNonzero (by norm_num)



abbrev Vec8 := Fin 8 → ℚ

def formQ (d : ℚ) (x : Vec8) (v : Vec8) := KSFull.pairing (vecQ d x) (vecQ d v)

variable {m : ℕ}

def constraints (d : ℚ) (x y : Fin m → Vec8) : Vec8 →ₗ[ℚ] (Fin m → ℚ × ℚ) where
  toFun v i := (formQ d (x i) v,formQ d (y i) v)
  map_add' v w := by
    funext i
    simp only [formQ,map_add,pairRight,Pi.add_apply]
    rfl
  map_smul' a v := by
    funext i
    simp only [formQ,map_smul,pairScaleRight,RingHom.id_apply,Pi.smul_apply]
    rfl

theorem kernel_test (d : ℚ) (x y : Fin m → Vec8) (hm : m < 4) :
    ∃ v : Vec8, v≠0 ∧ ∀ i, formQ d (x i) v = 0 ∧ formQ d (y i) v = 0 := by
  let T := constraints d x y
  have hn : ¬Function.Injective T := by
    intro h
    have hh := LinearMap.finrank_le_finrank_of_injective h
    rw [Module.finrank_pi_fintype,Module.finrank_pi_fintype,
      Module.finrank_prod,Module.finrank_self,Finset.sum_const,Finset.sum_const,
      Finset.card_univ,Finset.card_univ,Fintype.card_fin,Fintype.card_fin] at hh
    simp only [smul_eq_mul] at hh
    omega
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot'] at hn
  obtain ⟨v,hv⟩ := not_forall.mp hn
  obtain ⟨h0,hne⟩ := not_imp.mp hv
  refine ⟨v,hne,fun i => ?_⟩
  exact Prod.mk.inj (congrFun h0 i)

theorem fixed_vec (d : ℚ) (x : Vec8) : qProject (vecQ d x) = vecQ d x := by
  change qProject (∑ i, x i • eV d i) = ∑ i, x i • eV d i
  simp only [map_sum,map_smul,qprojV]

theorem mixed_anti (d : ℚ) (x v : Vec8) (h : formQ d x v = 0) :
    vecQ d x * vecQ d v = -(vecQ d v * vecQ d x) := by
  have he := antiFull _ _ (fixed_vec d x) (fixed_vec d v)
  unfold formQ at h
  rw [h,mul_zero,zero_smul] at he
  exact eq_neg_of_add_eq_zero_left he

theorem kernel_intertwines (d : ℚ) (x y v : Vec8)
    (hx : formQ d x v=0) (hy : formQ d y v=0) :
    intertwines ℚ d x y (vecQ d v) := by
  rw [rational_period,mul_assoc,mixed_anti _ _ _ hy,mul_neg,← mul_assoc,
    mixed_anti _ _ _ hx,neg_mul,neg_neg,mul_assoc]

end Actual

end
end KSFinal
