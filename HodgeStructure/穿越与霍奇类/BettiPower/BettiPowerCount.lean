import BettiPowerBox

noncomputable section
namespace BettiPower
open Real

variable {I J : Type*} [Fintype I] [Fintype J] (F : J → I → ℝ)

theorem boxes {H m : ℕ} (hm : 0 < m)
    (h : m ^ Fintype.card J < (H + 1) ^ Fintype.card I) :
    ∃ q : I → ℤ, q ≠ 0 ∧ (∀ i, |(q i : ℝ)| ≤ H) ∧
          ∃ p : J → ℤ, ∀ j, (m : ℝ) * |gap F q p j| < 1 := by
  classical
  let lift := fun a : I → Fin (H+1) => fun i => ((a i).val : ℤ)
  let f := fun a : I → Fin (H+1) => fun j => box m hm (value F (lift a) j)
  have hc : Fintype.card (J → Fin m) < Fintype.card (I → Fin (H+1)) := by
    simpa only [Fintype.card_fun,Fintype.card_fin] using h
  obtain ⟨a,b,hab,hf⟩ := Fintype.exists_ne_map_eq_of_card_lt f hc
  refine ⟨lift a - lift b,?_,?_,fun j => ⌊value F (lift a) j⌋ - ⌊value F (lift b) j⌋,?_⟩
  · intro hz
    apply hab
    have ht := sub_eq_zero.mp hz
    funext i
    apply Fin.ext
    exact_mod_cast (show ((a i).val : ℤ) = (b i).val from congrFun ht i)
  · intro i
    have ha : ((a i).val : ℝ) ≤ H := by exact_mod_cast Nat.le_of_lt_succ (a i).isLt
    have hb : ((b i).val : ℝ) ≤ H := by exact_mod_cast Nat.le_of_lt_succ (b i).isLt
    simp only [lift,Pi.sub_apply,Int.cast_sub,Int.cast_natCast,abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) (a i).val,
      Nat.cast_nonneg (α:=ℝ) (b i).val]
  · intro j
    rw [difference]
    exact width (congrFun hf j)

theorem strict_count {w v : ℕ} (hw : 0 < w) (t : ℝ) :
    ⌊exp (w*t)⌋₊ ^ v < (⌊exp (v*t)⌋₊ + 1) ^ w := by
  have h : (⌊exp (w*t)⌋₊ : ℝ) ^ v < ((⌊exp (v*t)⌋₊ : ℝ) + 1) ^ w := by
    calc
      _ ≤ exp (w*t) ^ v := by gcongr; exact Nat.floor_le (exp_pos _).le
      _ = exp (v*t) ^ w := by
        rw [← exp_natCast_mul,← exp_natCast_mul]
        congr 1
        ring
      _ < _ := by gcongr; exact Nat.lt_floor_add_one _
  exact_mod_cast h

end BettiPower
