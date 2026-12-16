import ParityOppositeNeutralMod

/-! The slope chart and conservative strip guard used by the exact
off-top checker. This verifies a geometric implication for a genuine
original gate, not correctness of an external enumeration. -/
noncomputable section
namespace MAIS.CoinLine.Parity.SingleTail
open Mixed Finset
set_option maxRecDepth 4096

theorem tie_price_nonzero {U : Hidden} {t : Site} (ht : g U t=0)
    (huniq : ∀ j, j≠t → g U j≠0) : U.2.1≠0 := by
  intro hb
  let p' := if p t=0 then (if c t=1 then 2 else 1) else 0
  have hp : p'≤L := by
    unfold p' L
    split_ifs <;> omega
  have hc : p'≠c t := by
    have H := (encoded t).2.1
    unfold p'
    split <;> rename_i h
    · split <;> omega
    · omega
  have hneq : p'≠p t := by
    unfold p'
    split
    · split <;> omega
    · omega
  obtain ⟨j,hj,hjc⟩ := (encoding_bijective p' (c t) hp (encoded t).2.1 (encoded t).2.2.1 hc).exists
  have hjt : j≠t := by
    intro H
    exact hneq (hj.symm.trans (congrArg p H))
  apply huniq j hjt
  simp only [g,gate,x,hb,zero_mul,add_zero,hjc] at ht ⊢
  exact ht

theorem tie_slope_chart {U : Hidden} {t : Site} (ht : g U t=0) (hb : U.2.1≠0)
    (X : Point) :
    gate U X=U.2.1*(X.1-p t+(U.2.2/U.2.1)*(X.2-c t)) := by
  have hr : U.2.2/U.2.1*U.2.1=U.2.2 := div_mul_cancel₀ _ hb
  simp only [g,gate,x] at ht ⊢
  linear_combination ht-(X.2-c t)*hr

theorem tie_slope_probe {U : Hidden} {t : Site} (ht : g U t=0) (hb : U.2.1≠0) :
    gate U (probe L)=U.2.1*((414:ℝ)-p t-(U.2.2/U.2.1)*c t) := by
  rw [tie_slope_chart ht hb,input.2.2.2.2]
  ring

theorem affine_interval {a b l u r : ℝ} (hl : l≤r) (hu : r≤u) :
    min (a+b*l) (a+b*u)≤a+b*r ∧ a+b*r≤max (a+b*l) (a+b*u) := by
  rcases le_total 0 b with h|h
  · have h1 := add_le_add_left (mul_le_mul_of_nonneg_left hl h) a
    have h2 := add_le_add_left (mul_le_mul_of_nonneg_left hu h) a
    exact ⟨(min_le_left ..).trans h1,h2.trans (le_max_right ..)⟩
  · have h1 := add_le_add_left (mul_le_mul_of_nonpos_left hl h) a
    have h2 := add_le_add_left (mul_le_mul_of_nonpos_left hu h) a
    exact ⟨(min_le_right ..).trans h2,h1.trans (le_max_left ..)⟩

def cutLow (p c l u a b : ℝ) :=
  min (min (p-l*(a-c)) (p-l*(b-c))) (min (p-u*(a-c)) (p-u*(b-c)))
def cutHigh (p c l u a b : ℝ) :=
  max (max (p-l*(a-c)) (p-l*(b-c))) (max (p-u*(a-c)) (p-u*(b-c)))

theorem strip_threshold_range {p c l u a b r k : ℝ}
    (hl : l≤r) (hu : r≤u) (ha : a≤k) (hb : k≤b) :
    cutLow p c l u a b ≤ p-r*(k-c) ∧ p-r*(k-c) ≤ cutHigh p c l u a b := by
  have hr : min (p-l*(k-c)) (p-u*(k-c))≤p-r*(k-c) ∧
      p-r*(k-c)≤max (p-l*(k-c)) (p-u*(k-c)) := by
    have hh := affine_interval (a:=p) (b:=-(k-c)) hl hu
    have e0 : p+(-(k-c))*l=p-l*(k-c) := by ring
    have e1 : p+(-(k-c))*u=p-u*(k-c) := by ring
    have e2 : p+(-(k-c))*r=p-r*(k-c) := by ring
    rwa [e0,e1,e2] at hh
  have hends (s : ℝ) : min (p-s*(a-c)) (p-s*(b-c))≤p-s*(k-c) ∧
      p-s*(k-c)≤max (p-s*(a-c)) (p-s*(b-c)) := by
    have hh := affine_interval (a:=p+s*c) (b:=-s) ha hb
    have r0 : p+s*c+(-s)*a=p-s*(a-c) := by ring
    have r1 : p+s*c+(-s)*b=p-s*(b-c) := by ring
    have r2 : p+s*c+(-s)*k=p-s*(k-c) := by ring
    rwa [r0,r1,r2] at hh
  refine ⟨(le_min ((min_le_left ..).trans (hends l).1)
      ((min_le_right ..).trans (hends u).1)).trans hr.1,hr.2.trans ?_⟩
  exact max_le ((hends l).2.trans (le_max_left ..)) ((hends u).2.trans (le_max_right ..))

/-- Guaranteed/possible activity at a price inside a strip, in the actual
normalized hidden chart. For the negative price coordinate the intervals
are prefixes instead of suffixes. -/
theorem original_strip_guards {U : Hidden} {t i : Site} (ht : g U t=0) (hb : U.2.1≠0)
    {l u a b : ℝ} (hl : l≤U.2.2/U.2.1) (hu : U.2.2/U.2.1≤u)
    (ha : a≤(c i:ℝ)) (hc : (c i:ℝ)≤b) :
    let lo := cutLow (p t) (c t) l u a b
    let hi := cutHigh (p t) (c t) l u a b
    (0<U.2.1 → (hi<(p i:ℝ) → 0<g U i) ∧ (0<g U i → lo<(p i:ℝ))) ∧
    (U.2.1<0 → ((p i:ℝ)<lo → 0<g U i) ∧ (0<g U i → (p i:ℝ)<hi)) := by
  dsimp only
  have h := strip_threshold_range (p:=(p t:ℝ)) (c:=(c t:ℝ)) hl hu ha hc
  have he : g U i = U.2.1*((p i:ℝ)-((p t:ℝ)-(U.2.2/U.2.1)*((c i:ℝ)-c t))) := by
    rw [g,tie_slope_chart ht hb]
    simp only [x]
    ring
  rw [he]
  constructor
  · intro hpos
    exact ⟨fun hh => mul_pos hpos (sub_pos.mpr (h.2.trans_lt hh)),
      fun hh => h.1.trans_lt (sub_pos.mp (pos_of_mul_pos_right hh hpos.le))⟩
  · intro hneg
    refine ⟨fun hh => mul_pos_of_neg_of_neg hneg (sub_neg.mpr (hh.trans_le h.1)),fun hh => ?_⟩
    have hz : (p i:ℝ)-((p t:ℝ)-(U.2.2/U.2.1)*((c i:ℝ)-c t))<0 := by
      by_contra! hz
      exact hh.not_ge (mul_nonpos_of_nonpos_of_nonneg hneg.le hz)
    exact (sub_neg.mp hz).trans_le h.2

#print axioms tie_price_nonzero
#print axioms tie_slope_probe
#print axioms strip_threshold_range
#print axioms original_strip_guards
end MAIS.CoinLine.Parity.SingleTail
