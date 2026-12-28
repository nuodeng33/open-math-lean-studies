module

public import AScalar.Slice

/-! MEAN-PAIR. Construct the guarded approximation with the prescribed ordered degrees before closure. -/
@[expose] public section
namespace MultiplicationBudget.AScalar
open Polynomial ABCCommon MeanPair
noncomputable section

variable {H D M Q S f g w p q F G r : ℝ[X]} {a b c d e z μ κ α t : ℝ}
  {U V W Y : Space ℝ} {m n : ℕ}


def scalar (M D w : ℝ[X]) (κ : ℝ) := M^2 - C κ * D^2 + w

lemma via_real (h : MeanPair.via 12 4 H M D) :
    Centered 8 H ∧ Via (addRow E H) 8 4 (addRow (addRow E H) D) ∧
    ∃ W, Via (addRow (addRow E H) D) 12 4 W ∧ M ∈ W := by
  obtain ⟨hh,⟨f,hf,g,hg,df,dg,h₄⟩,F,hF,G,hG,dF,dG,h₅⟩ := h
  refine ⟨hh,?_,_,ABCCommon.via hF hG dF dG (by decide) (by decide),h₅⟩
  rw [←sameRow h₄]
  exact ABCCommon.via hf (oldRow hg) df dg (by decide) (by decide)

lemma actual_six (h : MeanPair.via 12 4 H M D) (hm : Centered 16 M)
    (hd : Centered 12 D) (hw : w ∈ addRow (addRow E H) D) (hk : 0 < κ) :
    FromE (scalar M D w κ) := by
  obtain ⟨hh,h₄,W,h₅,hM⟩ := via_real h
  have hB : C (Real.sqrt κ)*D ∈ W := h₅.le (cMul _ (newRow _ _))
  have db : (C (Real.sqrt κ)*D).natDegree < 16 :=
    (natDegree_C_mul_le ..).trans_lt (hd.cap.trans_lt (by decide))
  have df := hm.toTop.plus db
  have dg : Top 16 (M-C (Real.sqrt κ)*D) := by
    rw [sub_eq_add_neg]
    exact hm.toTop.plus (by rw [natDegree_neg];exact db)
  have dw := ((h₄.cap (oct_cap hh) (by decide)) _ hw).trans_lt (by decide : 8+4 < 32)
  have he : scalar M D w κ = (M+C (Real.sqrt κ)*D)*(M-C (Real.sqrt κ)*D)+w := by
    rw [scalar,←sq_sub_sq,mul_pow,←map_pow,Real.sq_sqrt hk.le]
  rw [he]
  exact ⟨((df.mul dg).plus dw).degree,H,_,W,_,hh,h₄,h₅,
    ABCCommon.via (W.add_mem hM hB) (W.sub_mem hM hB) df.degree dg.degree
      (by decide) (by decide),(addRow W _).add_mem (newRow _ _) (oldRow (h₅.le hw))⟩

theorem corrected_via (hm : Centered 16 M) (hd : Centered 12 D) (hg : guarded M D) :
    MeanPair.via 12 4 (prefixH M D) (clean M D) D := by
  rw [clean_form hm hd]
  exact first_exact hg hd (tail_cap hm hd) _

theorem corrected_path (hm : Centered 16 M) (hd : Centered 12 D) (hg : guarded M D)
    (hw : w ∈ supplied M D) (hk : 0 < κ) (hα : α ≠ 0) (t : ℝ) :
    Path (act α t (scalar (clean M D) D w κ)) :=
  (actual_six (corrected_via hm hd hg) (clean_top hm D) hd hw hk).path.affine hα t

end
end MultiplicationBudget.AScalar
