import ParityMaskOrder

/-! Uniform rational enclosures for arbitrary tied masks, before and after
    allowing a perturbation of 10⁻⁴ in each transverse force coordinate. -/
noncomputable section
namespace MAIS.CoinLine.Parity.Original
open Plane

variable {m n : Choice} {x y : W}

theorem D1 (m : Choice) :
    (drift m).1 = 12/(308947*827^2) * (77540608096975 - 308947*(priceSkip m : ℝ)) := by
  rw [first_coord,← Length827Grid.numerators.1]
  norm_num [Length827Grid.numerator,priceSkip]

theorem D2 (m : Choice) :
    (drift m).2 = 12/(308947*827^2) * (125969738681040 - 308947*(coinSkip m : ℝ)) := by
  rw [second_coord,← Length827Grid.numerators.2]
  norm_num [Length827Grid.numerator,coinSkip]

def nearD (m : Choice) (x : W) :=
  |x.1 - (drift m).1| < 1/10000 ∧ |x.2 - (drift m).2| < 1/10000

theorem force_box (h : nearD m x) :
    4403 ≤ x.1 ∧ x.1 ≤ 4404 ∧ 7153 ≤ x.2 ∧ x.2 ≤ 7155 := by
  obtain ⟨a,b,c,d⟩ := skip_box m
  have ha : -(12510:ℝ) ≤ priceSkip m := by exact_mod_cast a
  have hb : (priceSkip m:ℝ) ≤ 16560 := by exact_mod_cast b
  have hc : -(7992:ℝ) ≤ coinSkip m := by exact_mod_cast c
  have hd : (coinSkip m:ℝ) ≤ 20160 := by exact_mod_cast d
  obtain ⟨h1,h2⟩ := h
  rw [D1,abs_lt] at h1
  rw [D2,abs_lt] at h2
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [ha,hb,hc,hd,h1,h2]

theorem coin_force_diff (h : nested m n) (hx : nearD m x) (hy : nearD n y) :
    -141/1000 ≤ x.2-y.2 ∧ x.2-y.2 ≤ 355/1000 := by
  obtain ⟨a,b⟩ := skip_difference h
  have ha : -(7992:ℝ) ≤ (coinSkip n:ℝ)-coinSkip m := by exact_mod_cast a
  have hb : (coinSkip n:ℝ)-coinSkip m ≤ 20160 := by exact_mod_cast b
  have h1 := abs_lt.mp hx.2
  have h2 := abs_lt.mp hy.2
  rw [D2] at h1 h2
  constructor <;> linarith only [ha,hb,h1,h2]

theorem suffix_force_diff (h : suffixOK m) (hn : ∀ i, 1 ≤ i → i ≤ 68 →
    Length827Bridge.onTie n i = false) (hx : nearD m x) (hy : nearD n y) :
    -1/1000 ≤ x.1-y.1 ∧ -1/1000 ≤ x.2-y.2 := by
  obtain ⟨a,b⟩ := skip_suffix h
  have hu : signLe emptyMask n := by
    intro i hi hi'
    split
    · exact fun he => (Bool.false_ne_true he).elim
    · exact fun he => (Bool.false_ne_true ((hn i hi hi').symm.trans he)).elim
  obtain ⟨c,d⟩ := skip_monotone hu
  have h1 := abs_lt.mp hx.1
  have h2 := abs_lt.mp hy.1
  have h3 := abs_lt.mp hx.2
  have h4 := abs_lt.mp hy.2
  have ha : (priceSkip m:ℝ) ≤ priceSkip n := by exact_mod_cast a.trans c
  have hb : (coinSkip m:ℝ) ≤ coinSkip n := by exact_mod_cast b.trans d
  rw [D1] at h1 h2
  rw [D2] at h3 h4
  constructor <;> linarith only [ha,hb,h1,h2,h3,h4]

end MAIS.CoinLine.Parity.Original
