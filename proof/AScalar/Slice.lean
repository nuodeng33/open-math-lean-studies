module

public import AScalar.Rows

/-! MEAN-PAIR. The scalar correction fixes the quotient and every input to the rational recovery. -/
@[expose] public section
namespace MultiplicationBudget.AScalar
open Polynomial ABCCommon MeanPair
noncomputable section

variable {H D M Q S f g w p q F G r : ℝ[X]} {a b c d e z μ κ α t : ℝ}
  {U V W Y : Space ℝ} {m n : ℕ}


def clean (M D : ℝ[X]) := correct M 11 (resR M D)
def tailR (M D : ℝ[X]) := clean M D - D*quotient 12 M D
def qa (M D : ℝ[X]) := (quotient 12 M D).coeff 2
def qb (M D : ℝ[X]) := (quotient 12 M D).coeff 1
def guarded (M D : ℝ[X]) := Guard D (tailR M D) (qa M D) (qb M D)
def prefixH (M D : ℝ[X]) := (recover D (tailR M D) (qa M D) (qb M D)).oct
def supplied (M D : ℝ[X]) := addRow (addRow E (prefixH M D)) D

lemma clean_top (hm : Centered 16 M) (D : ℝ[X]) : Centered 16 (clean M D) :=
  correct_center hm (by decide) _

lemma tail_cap (hm : Centered 16 M) (hd : Centered 12 D) : (tailR M D).natDegree ≤ 10 :=
  correct_cap (div_four hm.toTop hd.toTop (by decide)).2 rfl

lemma clean_form (hm : Centered 16 M) (hd : Centered 12 D) :
    clean M D = firstTarget D (tailR M D) (qa M D) (qb M D) ((quotient 12 M D).coeff 0) := by
  rw [firstTarget,qa,qb,←quart_expansion (div_center hm hd (by decide)),tailR,add_sub_cancel]

lemma clean_fixed (h : resR M D = 0) : clean M D = M := by simp [clean,correct,h]

lemma clean_rows (hm : Centered 16 M) (hd : Centered 12 D) :
    quotient 12 (clean M D) D = quotient 12 M D ∧
    resR (clean M D) D = 0 ∧ tailR (clean M D) D = tailR M D := by
  have he := quotient_unique (clean_top hm D).toTop hd.toTop (by decide)
    (A := quotient 12 M D) ((tail_cap hm hd).trans_lt (by decide))
  have hr : resR (clean M D) D = 0 := by
    rw [resR,he]
    exact coeff_eq_zero_of_natDegree_lt ((tail_cap hm hd).trans_lt (by decide))
  exact ⟨he,hr,by rw [tailR,clean_fixed hr,he];rfl⟩

theorem clean_preserves (hm : Centered 16 M) (hd : Centered 12 D) :
    (guarded (clean M D) D ↔ guarded M D) ∧
    prefixH (clean M D) D = prefixH M D ∧ supplied (clean M D) D = supplied M D := by
  obtain ⟨he,_,ht⟩ := clean_rows hm hd
  simp only [guarded,supplied,prefixH,qa,qb,he,ht,iff_self,eq_self,and_self]

lemma tail_rows (M D : ℝ[X]) :
    (tailR M D).coeff 10 = (M-D*quotient 12 M D).coeff 10 ∧
    (tailR M D).coeff 9 = (M-D*quotient 12 M D).coeff 9 ∧
    (tailR M D).coeff 7 = (M-D*quotient 12 M D).coeff 7 := by
  norm_num [tailR,clean,correct,coeff_X_pow]

theorem input_guard (M D : ℝ[X]) :
    guarded M D ↔ Guard D (M-D*quotient 12 M D) (qa M D) (qb M D) := by
  obtain ⟨i,j,k⟩ := tail_rows M D
  simp only [guarded,Guard,recover,OpenRows,pivot,i,j,k]

end
end MultiplicationBudget.AScalar
