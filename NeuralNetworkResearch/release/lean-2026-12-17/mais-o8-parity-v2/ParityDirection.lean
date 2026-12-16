import ParityMaskBox

/-! Order and forcing in unnormalized transverse coordinates. -/
noncomputable section
namespace MAIS.CoinLine.Parity.Original
open Plane Length827Trap

variable {w v x : W} {r : ℝ} {m n : Choice}

theorem cut_diff (i : ℕ) (w v : W) :
    lin (cut i) (w-v) = lin (cut i) w - lin (cut i) v := by
  simp only [lin,cut,Prod.fst_sub,Prod.snd_sub,Int.cast_zero];ring

theorem cut_scaled (i : ℕ) (r : ℝ) (x : W) :
    lin (cut i) (r • x) = r*lin (cut i) x := by
  simp only [lin,cut,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,Int.cast_zero];ring

theorem nested_on_negative (hr : 0 < r) (hm : selects m w) (hn : selects n v)
    (he : w-v = r • x) (hx : nearD m x) : nested m n := by
  intro i hi hu hi'
  have ht := force_box hx
  have hp : Plane.positive x := ⟨by linarith only [ht.1],by linarith only [ht.2.2.1]⟩
  have hh := cut_diff i w v
  rw [he,cut_scaled] at hh
  apply (hm i hi hu).mpr
  linarith only [hh,(hn i hi hu).mp hi',mul_pos hr (positive_active hp hi)]

theorem missing_first {i : ℕ} (hi : 1 ≤ i)
    (hw : 0 < w.2) (hg : lin (cut i) w ≤ 0) : w.1 < 0 := by
  by_contra! hn
  simp only [lin,cut] at hg
  push_cast at hg
  have hi' : (1:ℝ) ≤ i := by exact_mod_cast hi
  have a : 0 ≤ 3060*(255+5*(i:ℝ))+12 := by positivity
  have b : 0 < 3060*12*(i:ℝ)-5 := by linarith
  linarith only [hg,mul_nonneg a hn,mul_pos b hw]

theorem suffix_on_left (hm : selects m w) (hw : w.1 < 0) (hw' : 0 < w.2) :
    suffixOK m := by
  intro i j hi hi' hj hj' ho
  have h := (hm i hi (by omega)).mp ho
  have ht : 0 < 5*w.1 + 12*w.2 := by
    by_contra! he
    simp only [lin,cut] at h
    push_cast at h
    linarith only [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℝ) i) he,hw,hw',h]
  have he : lin (cut j) w - lin (cut i) w =
      3060000000*((j:ℝ)-i)*(5*w.1+12*w.2) := by
    simp only [cut,lin];push_cast;ring
  have hl : (i:ℝ) < j := Nat.cast_lt.mpr (by omega)
  apply (hm j (by omega) hj').mpr
  linarith only [he,h,mul_pos (sub_pos.mpr hl) ht]

theorem all_off (hn : selects n v) (hr : 0 < r) (h1 : v.1 ≤ -4403*r)
    (h2 : v.2 ≤ 2347*r) : ∀ i, 1 ≤ i → i ≤ 68 → Length827Bridge.onTie n i = false := by
  intro i hi hu
  apply Bool.eq_false_iff.mpr
  intro h
  have hg := (hn i hi hu).mp h
  simp only [lin,cut] at hg
  push_cast at hg
  have hi' : (1:ℝ) ≤ i := by exact_mod_cast hi
  have hu' : (i:ℝ) ≤ 68 := by exact_mod_cast hu
  have a : 0 ≤ 3060*(255+5*(i:ℝ))+12 := by positivity
  have b : 0 ≤ 3060*12*(i:ℝ)-5 := by linarith
  linarith only [hg,mul_le_mul_of_nonneg_left h1 a,mul_le_mul_of_nonneg_left h2 b,
    mul_le_mul_of_nonneg_right hu' hr.le,hr]

end MAIS.CoinLine.Parity.Original
