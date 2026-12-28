module

public import AEndWinding.CrossingLift

@[expose] public section
namespace MultiplicationBudget.AEndWinding
open Set Filter Topology unitInterval
noncomputable section
local instance : Fact (0 < (2*Real.pi : ℝ)) := ⟨by positivity⟩

theorem one_down_arc (A B : ℝ → ℝ) (hne : ∀ r,(A r,B r)≠(0,0))
    (hA : Continuous A) (hB : Continuous B) (heA : A 1=A 0) (heB : B 1=B 0)
    (α : C(I,ℝ)) (hα : ((↑) : ℝ → AddCircle (2*Real.pi)) ∘ α=directionLoop A B hne hA hB heA heB)
    (r r₀ : ℝ) (hr : 0<r) (hr1 : r<1) (hr₀ : 0<r₀)
    (hz : A r=0) (hp : 0<B r) (hc : OrientedCross A r (B r)) :
    ∃ ε : ℝ, 0<ε ∧ ε<r₀ ∧ 0<r-ε ∧ r+ε<1 ∧ downCross (seamHeight α (r-ε)) (seamHeight α (r+ε)) := by
  obtain ⟨k,hk⟩ := (height_integer_iff A B hne hA hB heA heB α hα r ⟨hr.le,hr1.le⟩).2 ⟨hz,hp⟩
  obtain ⟨_,δ,hδ,hL,hR⟩ := hc
  have hC := (seamHeight_cont α).continuousAt (x:=r)
  have hnear : ∀ᶠ t in 𝓝 r, |seamHeight α t-(k:ℝ)|<1/4 := by
    have hh : ContinuousAt (fun t => |seamHeight α t-(k:ℝ)|) r := (hC.sub continuousAt_const).abs
    exact ContinuousAt.eventually_lt hh continuousAt_const (by rw [hk,sub_self,abs_zero]; norm_num)
  obtain ⟨ρ,hρ,Hρ⟩ := Metric.eventually_nhds_iff.mp hnear
  let ε := min r₀ (min δ (min ρ (min r (1-r))))/2
  have hε : 0<ε := by dsimp [ε]; positivity
  have hε0 : ε<r₀ := by dsimp [ε]; linarith [min_le_left r₀ (min δ (min ρ (min r (1-r))))]
  have hεδ : ε<δ := by dsimp [ε]; linarith [le_trans (min_le_right r₀ _) (min_le_left δ (min ρ (min r (1-r))))]
  have hερ : ε<ρ := by dsimp [ε]; linarith [le_trans (min_le_right r₀ _) (le_trans (min_le_right δ _) (min_le_left ρ (min r (1-r))))]
  have hεr : ε<r := by dsimp [ε]; linarith [le_trans (min_le_right r₀ _) (le_trans (min_le_right δ _) (le_trans (min_le_right ρ _) (min_le_left r (1-r))))]
  have hε1 : ε<1-r := by dsimp [ε]; linarith [le_trans (min_le_right r₀ _) (le_trans (min_le_right δ _) (le_trans (min_le_right ρ _) (min_le_right r (1-r))))]
  have hL' : A (r-ε)<0 := by
    have hh := hL (r-ε) ⟨by linarith,by linarith⟩
    by_contra H
    exact (not_lt_of_ge (mul_nonneg (le_of_not_gt H) hp.le)) hh
  have hR' : 0<A (r+ε) := (mul_pos_iff_of_pos_right hp).mp (hR _ ⟨by linarith,by linarith⟩)
  have hlc := lift_cos_eq A B hne hA hB heA heB α hα (r-ε) ⟨by linarith,by linarith⟩
  have hrc := lift_cos_eq A B hne hA hB heA heB α hα (r+ε) ⟨by linarith,by linarith⟩
  have hnL : 0<‖pairComplex A B (r-ε)‖ := norm_pos_iff.mpr (pairComplex_ne A B hne _)
  have hnR : 0<‖pairComplex A B (r+ε)‖ := norm_pos_iff.mpr (pairComplex_ne A B hne _)
  have hcloseL := Hρ (y:=r-ε) (by rw [Real.dist_eq,show r-ε-r= -ε by ring,abs_neg,abs_of_pos hε]; exact hερ)
  have hcloseR := Hρ (y:=r+ε) (by rw [Real.dist_eq,show r+ε-r=ε by ring,abs_of_pos hε]; exact hερ)
  have hl := height_above_of_neg α (r-ε) k hcloseL (by rw [hlc]; exact div_neg_of_neg_of_pos hL' hnL)
  have hr' := height_below_of_pos α (r+ε) k hcloseR (by rw [hrc]; exact div_pos hR' hnR)
  refine ⟨ε,hε,hε0,by linarith,by linarith,k,hl,?_,?_,hr'⟩
  · linarith [(abs_lt.mp hcloseL).2]
  · linarith [(abs_lt.mp hcloseR).1]

theorem direction_winding_of_two_real_seams (A B : ℝ → ℝ) (hne : ∀ r,(A r,B r)≠(0,0))
    (hA : Continuous A) (hB : Continuous B) (heA : A 1=A 0) (heB : B 1=B 0)
    (r s : ℝ) (hr : 0<r) (hrs : r<s) (hs : s<1)
    (hcrossR : OrientedCross A r (B r)) (hcrossS : OrientedCross A s (B s))
    (hseam : ∀ t∈Icc (0:ℝ) 1, (A t=0 ∧ 0<B t) ↔ t=r ∨ t=s) :
    loopWinding (directionLoop A B hne hA hB heA heB)=-2 := by
  obtain ⟨α,hα⟩ := lift_exists (directionLoop A B hne hA hB heA heB)
  have hpR := (hseam r ⟨hr.le,by linarith⟩).2 (Or.inl rfl)
  have hpS := (hseam s ⟨by linarith,hs.le⟩).2 (Or.inr rfl)
  let r₀ := (s-r)/3
  have hr₀ : 0<r₀ := by dsimp [r₀]; linarith
  obtain ⟨ε,hε,hε0,hRa,hRb,hRcross⟩ := one_down_arc A B hne hA hB heA heB α hα r r₀ hr
    (hrs.trans hs) hr₀ hpR.1 hpR.2 hcrossR
  obtain ⟨δ,hδ,hδ0,hSa,hSb,hScross⟩ := one_down_arc A B hne hA hB heA heB α hα s r₀
    (hr.trans hrs) hs hr₀ hpS.1 hpS.2 hcrossS
  have hmid : r+ε<s-δ := by dsimp [r₀] at hε0 hδ0; linarith
  have hn (t : ℝ) (ht : t∈Icc (0:ℝ) 1) (hr' : t≠r) (hs' : t≠s) (k : ℤ) :
      seamHeight α t≠k := by
    intro h
    have he := (height_integer_iff A B hne hA hB heA heB α hα t ht).1 ⟨k,h⟩
    rcases (hseam t ht).1 he with h|h
    · exact hr' h
    · exact hs' h
  refine winding_two_down_arcs _ α hα (Real.pi/2) (seamHeight α) (seamHeight_cont α).continuousOn
    ?_ (r-ε) (r+ε) (s-δ) (s+δ) hRa.le (by linarith) hmid.le (by linarith) hSb.le ?_ hRcross ?_ hScross ?_
  · intro t
    unfold seamHeight
    rw [extendedAngle_eq]
  · intro t ht k
    exact hn t ⟨ht.1,by linarith [ht.2]⟩ (by intro he; linarith [ht.2]) (by intro he; linarith [ht.2]) k
  · intro t ht k
    exact hn t ⟨by linarith [ht.1],by linarith [ht.2]⟩ (by intro he; linarith [ht.1]) (by intro he; linarith [ht.2]) k
  · intro t ht k
    exact hn t ⟨by linarith [ht.1],ht.2⟩ (by intro he; linarith [ht.1]) (by intro he; linarith [ht.1]) k

theorem direction_winding_of_four_ordered (A B : ℝ → ℝ) (hne : ∀ r,(A r,B r)≠(0,0))
    (hA : Continuous A) (hB : Continuous B) (heA : A 1=A 0) (heB : B 1=B 0)
    (a b c e : ℝ) (ha : 0<a) (hab : a<b) (hbc : b<c) (hce : c<e) (he : e<1)
    (roots : ∀ r∈Icc (0:ℝ) 1, A r=0 ↔ r=a ∨ r=b ∨ r=c ∨ r=e)
    (hc : ∀ r∈Icc (0:ℝ) 1, A r=0 → OrientedCross A r (B r)) :
    loopWinding (directionLoop A B hne hA hB heA heB)=-2 := by
  have haI : a∈Icc (0:ℝ) 1 := ⟨ha.le,by linarith⟩
  have hbI : b∈Icc (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  have hcI : c∈Icc (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  have heI : e∈Icc (0:ℝ) 1 := ⟨by linarith,he.le⟩
  obtain ⟨r,s,hr,hrs,hs,hrC,hsC,H⟩ := two_positive_seams A B hA a b c e ha hab hbc hce he roots
    (hc a haI ((roots a haI).2 (Or.inl rfl)))
    (hc b hbI ((roots b hbI).2 (Or.inr (Or.inl rfl))))
    (hc c hcI ((roots c hcI).2 (Or.inr (Or.inr (Or.inl rfl)))))
    (hc e heI ((roots e heI).2 (Or.inr (Or.inr (Or.inr rfl)))))
  exact direction_winding_of_two_real_seams A B hne hA hB heA heB r s hr hrs hs hrC hsC H

end
end MultiplicationBudget.AEndWinding
