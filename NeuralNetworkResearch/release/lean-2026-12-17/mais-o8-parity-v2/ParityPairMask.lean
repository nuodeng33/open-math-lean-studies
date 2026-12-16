import ParityDirection

/-! A rational barrier replaces the convex-envelope calculation in (5).
    The same barrier works throughout the entire curvature interval.
    The pair relations use physical amplitudes (not normalized orbits). -/
noncomputable section
namespace MAIS.CoinLine.Parity.Original
open Plane Length827Trap

def PairStep (r s t : ℝ) (w v z : W) :=
  0 < r ∧ s ≤ 99997/100000*r ∧ t ≤ 99997/100000*s ∧
  ∃ (m n : Choice) (x y : W), selects m w ∧ selects n v ∧ nearD m x ∧ nearD n y ∧
    w-v = r • x ∧ z-v = s • y

variable {r s t : ℝ} {w v z : W}

theorem pair_coin (h : PairStep r s t w v z) :
    z.2 < w.2 ∧ w.2-9500*r ≤ z.2-9500*t := by
  obtain ⟨hr,hs,ht,m,n,x,y,hm,hn,hx,hy,hw,hz⟩ := h
  have h1 : w.2 - v.2 = r*x.2 := congrArg Prod.snd hw
  have h2 : z.2 - v.2 = s*y.2 := congrArg Prod.snd hz
  obtain ⟨hl,hu⟩ := coin_force_diff (nested_on_negative hr hm hn hw hx) hx hy
  obtain ⟨_,_,h3,h4⟩ := force_box hy
  have hd : 0 ≤ r-s := by linarith only [hr,hs]
  constructor
  · linarith only [h1,h2,hr,hs,mul_le_mul_of_nonneg_left hl hr.le,
      mul_le_mul_of_nonneg_left h3 hd]
  · linarith only [h1,h2,hr,hs,ht,mul_le_mul_of_nonneg_left hu hr.le,
      mul_le_mul_of_nonneg_left h4 hd]

theorem pair_missing (h : PairStep r s t w v z) (hw0 : 0 < w.2) (hw1 : w.2 ≤ 9500*r)
    {i : ℕ} (hi : 1 ≤ i) (hneg : lin (cut i) w ≤ 0) :
    lin (cut i) z < lin (cut i) w := by
  have hco := (pair_coin h).1
  obtain ⟨hr,hs,_,m,n,x,y,hm,hn,hx,hy,hw,hz⟩ := h
  have h1 : w.2 - v.2 = r*x.2 := congrArg Prod.snd hw
  have h2 : w.1 - v.1 = r*x.1 := congrArg Prod.fst hw
  have h3 : z.1 - v.1 = s*y.1 := congrArg Prod.fst hz
  have h4 : w.1 < 0 := missing_first hi hw0 hneg
  have hv1 : v.1 ≤ -4403*r := by
    linarith only [h2,h4,mul_le_mul_of_nonneg_left (force_box hx).1 hr.le]
  have hv2 : v.2 ≤ 2347*r := by
    linarith only [h1,hw1,mul_le_mul_of_nonneg_left (force_box hx).2.2.1 hr.le]
  have hd : 0 ≤ r-s := by linarith only [hr,hs]
  have hx1 := (suffix_force_diff (suffix_on_left hm h4 hw0) (all_off hn hr hv1 hv2) hx hy).1
  have hx2 := (force_box hy).1
  have hpr : 0 < w.1-z.1 := by
    linarith only [h2,h3,hr,hs,mul_le_mul_of_nonneg_left hx1 hr.le,
      mul_le_mul_of_nonneg_left hx2 hd]
  have he := positive_active (w:=w-z) ⟨hpr,sub_pos.mpr hco⟩ hi
  rwa [cut_diff,sub_pos] at he

end MAIS.CoinLine.Parity.Original
