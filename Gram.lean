module

public import MinSupport
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology
open scoped RealInnerProductSpace
namespace Dictionary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {m : ℕ} {U : Dict E m} {y : E} {z : Code m} {lam : ℝ}

open Matrix

def gram (U : Dict E m) (J : Finset (Fin m)) : Matrix J J ℝ :=
  Matrix.of fun i j => ⟪(U i:E), (U j:E)⟫

def rhs (lam : ℝ) (y : E) (U : Dict E m) (J : Finset (Fin m)) : J → ℝ :=
  fun i => ⟪(U i:E),y⟫ - lam

def weights (lam : ℝ) (y : E) (U : Dict E m) (J : Finset (Fin m)) :=
  (gram U J)⁻¹ *ᵥ rhs lam y U J

def correction (lam : ℝ) (y : E) (U : Dict E m) (J : Finset (Fin m)) :=
  rhs lam y U J ⬝ᵥ weights lam y U J

def Accept (lam : ℝ) (y : E) (U : Dict E m) (J : Finset (Fin m)) : Prop :=
  LinearIndependent ℝ (fun i : J => (U i : E)) ∧ 0 ≤ weights lam y U J ∧
    Feasible lam U (y - synth U J (weights lam y U J))

variable {J : Finset (Fin m)}

theorem gram_row (U : Dict E m) (c : J → ℝ) (j : J) :
    (gram U J *ᵥ c) j = ⟪(U j:E), synth U J c⟫ := by
  simp only [mulVec,gram,of_apply,dotProduct,synth,inner_sum,real_inner_smul_right]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem gram_norm (U : Dict E m) (c : J → ℝ) :
    (gram U J *ᵥ c) ⬝ᵥ c = ‖synth U J c‖^2 := by
  conv_rhs => rw [← real_inner_self_eq_norm_sq]
  rw [dotProduct]
  conv_rhs => lhs; unfold synth
  rw [sum_inner]
  exact Finset.sum_congr rfl fun i _ => by rw [gram_row,real_inner_smul_left,mul_comm]

theorem gram_unit (hi : LinearIndependent ℝ (fun i : J => (U i : E))) :
    IsUnit (gram U J).det := by
  rw [← Matrix.isUnit_iff_isUnit_det,← Matrix.mulVec_injective_iff_isUnit]
  intro c d h
  have hz : gram U J *ᵥ (c - d) = 0 := by rw [Matrix.mulVec_sub,h,sub_self]
  have hh := gram_norm U (c - d)
  rw [hz,zero_dotProduct] at hh
  have h0 : synth U J (c - d) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hh.symm)
  exact sub_eq_zero.mp (funext (Fintype.linearIndependent_iff.mp hi (c - d) h0))

theorem weights_eq (hi : LinearIndependent ℝ (fun i : J => (U i : E))) {c : J → ℝ} :
    c = weights lam y U J ↔ gram U J *ᵥ c = rhs lam y U J := by
  constructor
  · rintro rfl
    rw [weights,mulVec_mulVec,Matrix.mul_nonsing_inv _ (gram_unit hi),one_mulVec]
  intro he
  rw [weights,← he,mulVec_mulVec,Matrix.nonsing_inv_mul _ (gram_unit hi),one_mulVec]

theorem accept_exists (hl : 0 < lam) (y : E) (U : Dict E m) :
    ∃ J, Accept lam y U J := by
  obtain ⟨z,hz,hi⟩ := independent_optimum hl y U
  let J := supp z
  let c := fun i : J => z i
  have hf : fit U z = synth U J c := (congrArg (fit U) (extend_restrict hz.1)).symm.trans
    (fit_extend c)
  obtain ⟨hv,ht⟩ := kkt hl hz
  rw [hf] at hv ht
  have he : c = weights lam y U J := by
    apply (weights_eq hi).mpr
    funext j
    have h := ht j ((mem_supp _).mp j.property)
    rw [real_inner_comm,inner_sub_right] at h
    rw [gram_row]
    unfold rhs
    linarith
  refine ⟨J,hi,?_,?_⟩
  · rw [← he]
    exact fun i => hz.1 i
  · rw [← he]
    exact hv

theorem accept_minimizes (hl : 0 < lam) (ha : Accept lam y U J) :
    Minimizes lam y U (extend J (weights lam y U J)) := by
  have hn : 0 ≤ extend J (weights lam y U J) := by
    intro i
    by_cases hi : i ∈ J
    · simpa only [extend,dif_pos hi,Pi.zero_apply] using
        (show 0 ≤ weights lam y U J ⟨i,hi⟩ from ha.2.1 ⟨i,hi⟩)
    · simp [extend,hi]
  rw [kkt_iff hl hn,fit_extend]
  refine ⟨ha.2.2,fun i hi => ?_⟩
  have h : i ∈ J := by
    by_contra hx
    simp [extend,hx] at hi
  have he := congrFun ((weights_eq (lam := lam) (y := y) ha.1).mp rfl) ⟨i,h⟩
  rw [gram_row] at he
  change ⟪(U i:E),_⟫ = ⟪(U i:E),y⟫ - lam at he
  rw [real_inner_comm,inner_sub_right,he]
  ring

theorem accept_value (hl : 0 < lam) (ha : Accept lam y U J) :
    loss lam y U = (‖y‖^2 - correction lam y U J) / 2 := by
  have hc : correction lam y U J = ‖synth U J (weights lam y U J)‖^2 := by
    unfold correction
    exact (congrArg (fun x => x ⬝ᵥ weights lam y U J)
      ((weights_eq (lam := lam) (y := y) ha.1).mp rfl)).symm.trans (gram_norm _ _)
  rw [← dual_eq hl (accept_minimizes hl ha),fit_extend,dual,inner_sub_left,
      real_inner_self_eq_norm_sq,norm_sub_sq_real,hc,real_inner_comm y]
  ring

@[simp] theorem empty_support :
    correction lam y U ∅ = 0 := by simp [correction,dotProduct]

#print axioms gram_unit
#print axioms accept_exists
#print axioms accept_value
end Dictionary
