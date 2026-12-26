module

public import TR03.ReverseBarrier
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Principal deletion by a shifting lower barrier. -/
@[expose] public section
set_option autoImplicit false
noncomputable section

namespace TR03.Reverse
open Matrix Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Sq ι} {χ : ℝ}

theorem saved_one (G : Sq ι) (i : ι) :
    G.trace - err G {i} = (G i i)⁻¹ * (G*G) i i := by
  let S : Finset ι := {i}
  let _ : Subsingleton S := ⟨by
    intro a b
    exact Subtype.ext ((mem_singleton.mp a.property).trans (mem_singleton.mp b.property).symm)⟩
  rw [saved_trace,Matrix.inv_subsingleton,Matrix.trace]
  simp only [diag_apply,diagonal_mul,Ring.inverse_eq_inv,principal,submatrix_apply]
  refine (sum_finset_coe (fun j => (G j j)⁻¹ * (G*G) j j) S).trans ?_
  exact sum_singleton _ _

theorem delete_one (hA : A.PosDef) (hc : 0 < χ) (hN : 2 ≤ Fintype.card ι)
    (hb : (A⁻¹).trace ≤ χ) :
    ∃ S : Finset ι, S.card+1=Fintype.card ι ∧
      (principal (A-χ⁻¹ • (1 : Sq ι)) S).PosDef ∧
      invTrace (A-χ⁻¹ • (1 : Sq ι)) S ≤ χ := by
  let B := A-χ⁻¹ • (1 : Sq ι)
  let G := B⁻¹
  obtain ⟨hp,he⟩ := trace_barrier hA hc hN hb
  have hsum : ∑ i, ((G.trace-χ)*G i i) ≤ ∑ i, (G*G) i i := by
    rw [← mul_sum]
    exact he
  have hu : (univ : Finset ι).Nonempty := card_pos.mp (by rw [card_univ]; omega)
  obtain ⟨i,_,hi⟩ := exists_le_of_sum_le hu hsum
  refine ⟨({i} : Finset ι)ᶜ, by rw [card_compl,card_singleton]; omega,
    pos_principal hp _,?_⟩
  have hx : G.trace - err G {i} = (G i i)⁻¹ * (G*G) i i := saved_one G i
  have hdiag : 0 < G i i := hp.inv.diag_pos
  have hbound : G.trace-χ ≤ G.trace-err G {i} := by
    rw [hx,le_inv_mul_iff₀ hdiag,mul_comm]
    exact hi
  have hfinal : err G {i} ≤ χ := by linarith only [hbound]
  rw [schur hp.inv,nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr hp.det_pos.ne')] at hfinal
  exact hfinal

/-- Delete j indices, increasing the lower barrier by j / χ. The
surviving indices are presented as an injection with a fixed finite domain. -/
theorem delete_many (j : ℕ) {a : ℕ} (ha : 0 < a)
    (hN : a+j=Fintype.card ι) (hA : A.PosDef) (hc : 0 < χ)
    (hb : (A⁻¹).trace ≤ χ) :
    ∃ f : Fin a ↪ ι, (A.submatrix f f - ((j:ℝ)*χ⁻¹) • (1 : Sq (Fin a))).PosDef := by
  induction j generalizing ι with
  | zero =>
    let e : Fin a ≃ ι := Fintype.equivOfCardEq (by rw [Fintype.card_fin]; omega)
    refine ⟨e.toEmbedding,?_⟩
    rw [Nat.cast_zero,zero_mul,zero_smul,sub_zero]
    exact hA.submatrix e.injective
  | succ j ih =>
    obtain ⟨S,hS,hp,hu⟩ := delete_one hA hc (by omega) hb
    obtain ⟨g,hg⟩ := ih (ι := S) (by rw [Fintype.card_coe]; omega) hp hu
    let f : Fin a ↪ ι := ⟨fun u => (g u).val, Subtype.val_injective.comp g.injective⟩
    refine ⟨f,?_⟩
    change ((A-χ⁻¹ • (1 : Sq ι)).submatrix f f -
      ((j:ℝ)*χ⁻¹) • (1 : Sq (Fin a))).PosDef at hg
    have he : (A-χ⁻¹ • (1 : Sq ι)).submatrix f f =
        A.submatrix f f - χ⁻¹ • ((1 : Sq ι).submatrix f f) := rfl
    rw [he,Matrix.submatrix_one _ f.injective,sub_sub,← add_smul] at hg
    rwa [Nat.cast_succ,show ((j:ℝ)+1)*χ⁻¹=χ⁻¹+j*χ⁻¹ by ring]

end TR03.Reverse
