module

public import LogRank.CelsiusTint
public import LogRank.BrookGradOperator

/-! Multipliers, marked positions and derivatives of an ordered word. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Celsius

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Square.Fast Square.Fast.Brook

variable {I J : Type} [Fintype I] [Fintype J] {d k m n : ℕ}
    {F G : FieldOf I} {a b g : I → ℝ} {ρ : ℝ}

def gain (a : I → ℝ) (w : Tape I n) := ∏ j, a (w j)
def charge (g : I → ℝ) (w : Tape I n) := ∑ j, g (w j)

omit [Fintype I] in
theorem gain_cons (a : I → ℝ) (i : I) (w : Tape I n) :
    gain a (Match.cons i w) = a i * gain a w := by
  simp only [gain,Fin.prod_univ_succ,Match.cons_zero,Match.cons_succ]

omit [Fintype I] in
theorem charge_cons (g : I → ℝ) (i : I) (w : Tape I n) :
    charge g (Match.cons i w) = g i + charge g w := by
  simp only [charge,Fin.sum_univ_succ,Match.cons_zero,Match.cons_succ]

theorem word_tint (a : I → ℝ) (w : Tape I n) (hf : Within k F) :
    wordPart w (tintField a F) = (gain a w:ℂ) • tintField a (wordPart w F) := by
  induction n generalizing k F with
  | zero => simp [wordPart_zero,gain]
  | succ n ih =>
    obtain ⟨⟨i,y⟩,rfl⟩ := (prependSlot _ _).surjective w
    change wordPart (Match.cons i y) _ = (gain a (Match.cons i y):ℂ) •
      tintField a (wordPart (Match.cons i y) F)
    rw [wordPart_cons,part_tint a i hf,(ConstantOp.word y).scale (within_tint a (hf.part i)),
      ih y (hf.part i),wordPart_cons,smul_smul,gain_cons,Complex.ofReal_mul]

abbrev Index (I : Type) (d : ℕ) := Σ t : Fin (d+1), Tape I t.val

def fee (p : Index I d) := (p.1.val.factorial:ℝ)⁻¹
def sample (p : Index I d) (F : FieldOf I) := wordPart p.2 F

omit [Fintype I] in
theorem fee_nn (p : Index I d) : 0 ≤ fee p := by unfold fee; positivity

theorem within_sample (p : Index I d) (hf : Within k F) : Within k (sample p F) :=
  (within_wordPart hf p.2).mono (Nat.sub_le _ _)

theorem sample_tint (a : I → ℝ) (p : Index I d) (hf : Within k F) :
    sample p (tintField a F) = (gain a p.2:ℂ) • tintField a (sample p F) :=
  word_tint a p.2 hf

theorem index_sum (f : ∀ n : ℕ, Tape I n → ℝ) (m : ℕ) :
    (∑ p : Index I m, fee p * f p.1.val p.2) =
      ∑ n ∈ range (m+1), (n.factorial:ℝ)⁻¹ * ∑ w, f n w := by
  rw [Fintype.sum_sigma,← Fin.sum_univ_eq_sum_range]
  simp only [fee,← Finset.mul_sum]

end LogRank.Celsius
