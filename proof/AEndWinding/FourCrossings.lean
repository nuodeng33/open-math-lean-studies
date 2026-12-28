module

public import AEndWinding.RootOrder
public import Mathlib.Analysis.Calculus.Deriv.Slope

@[expose] public section
namespace MultiplicationBudget.AEndWinding
open Set Filter Topology
noncomputable section

def OrientedCross (A : ℝ → ℝ) (r b : ℝ) : Prop :=
  b≠0 ∧ ∃ ε>0, (∀ t∈Ioo (r-ε) r, A t*b<0) ∧ (∀ t∈Ioo r (r+ε), 0<A t*b)

theorem orientedCross_of_deriv_same_sign (A : ℝ → ℝ) (r b : ℝ) (hr : A r=0)
    (h : 0<deriv A r*b) : OrientedCross A r b := by
  have hb : b≠0 := fun hz=>by rw [hz,mul_zero] at h; linarith
  have hd : deriv A r≠0 := fun hz=>by rw [hz,zero_mul] at h; linarith
  have H := (differentiableAt_of_deriv_ne_zero hd).hasDerivAt
  have ht := H.tendsto_slope.mul_const b
  have he : ∀ᶠ t in 𝓝[≠] r, 0<slope A r t*b := ht.eventually (Ioi_mem_nhds h)
  obtain ⟨ε,hε,HE⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp he)
  refine ⟨hb,ε,hε,?_,?_⟩
  · intro t ht
    have hne : t≠r := ne_of_lt ht.2
    have Hpos := HE (y:=t) (by rw [Real.dist_eq,abs_lt]; exact ⟨by linarith [ht.1],by linarith [ht.2]⟩) (by simpa using hne)
    rw [slope_def_field,hr,sub_zero] at Hpos
    have heq : (A t/(t-r)*b)*(t-r)=A t*b := by field_simp [sub_ne_zero.mpr hne]
    rw [←heq]
    exact mul_neg_of_pos_of_neg Hpos (sub_neg.mpr ht.2)
  · intro t ht
    have hne : t≠r := ne_of_gt ht.1
    have Hpos := HE (y:=t) (by rw [Real.dist_eq,abs_lt]; exact ⟨by linarith [ht.1],by linarith [ht.2]⟩) (by simpa using hne)
    rw [slope_def_field,hr,sub_zero] at Hpos
    have heq : (A t/(t-r)*b)*(t-r)=A t*b := by field_simp [sub_ne_zero.mpr hne]
    rw [←heq]
    exact mul_pos Hpos (sub_pos.mpr ht.1)

theorem sign_constant_no_zero (A : ℝ → ℝ) (ha : Continuous A)
    (s t : ℝ) (hst : s<t) (hn : ∀ u∈Icc s t, A u≠0) :
    0<A s ↔ 0<A t := by
  constructor
  · intro hs
    by_contra H
    obtain ⟨u,hu,h0⟩ := intermediate_value_Icc' hst.le ha.continuousOn
      (show 0∈Icc (A t) (A s) from ⟨le_of_not_gt H,hs.le⟩)
    exact hn u hu h0
  · intro ht
    by_contra H
    obtain ⟨u,hu,h0⟩ := intermediate_value_Icc hst.le ha.continuousOn
      (show 0∈Icc (A s) (A t) from ⟨le_of_not_gt H,ht.le⟩)
    exact hn u hu h0

theorem adjacent_cross_opposite (A : ℝ → ℝ) (ha : Continuous A) (r s b c : ℝ)
    (hrs : r<s) (hno : ∀ t∈Ioo r s, A t≠0)
    (hr : OrientedCross A r b) (hs : OrientedCross A s c) :
    (0<b ↔ c<0) := by
  obtain ⟨hb,ε,hε,_,hR⟩ := hr
  obtain ⟨hc,δ,hδ,hL,_⟩ := hs
  let u := r+min ε ((s-r)/3)/2
  let v := s-min δ ((s-r)/3)/2
  have hru : r<u := by dsimp [u]; have := lt_min hε (show 0<(s-r)/3 by linarith); linarith
  have hus : u<s := by dsimp [u]; linarith [min_le_right ε ((s-r)/3)]
  have hrv : r<v := by dsimp [v]; linarith [min_le_right δ ((s-r)/3)]
  have hvs : v<s := by dsimp [v]; have := lt_min hδ (show 0<(s-r)/3 by linarith); linarith
  have huv : u<v := by dsimp [u,v]; linarith [min_le_right ε ((s-r)/3), min_le_right δ ((s-r)/3)]
  have huR : 0<A u*b := hR u ⟨hru,by dsimp [u]; linarith [min_le_left ε ((s-r)/3)]⟩
  have hvL : A v*c<0 := hL v ⟨by dsimp [v]; linarith [min_le_left δ ((s-r)/3)],hvs⟩
  have hconst := sign_constant_no_zero A ha u v huv (fun q hq=>hno q ⟨hru.trans_le hq.1,hq.2.trans_lt hvs⟩)
  constructor
  · intro hp
    have hAu := (mul_pos_iff_of_pos_right hp).mp huR
    have hAv := hconst.mp hAu
    by_contra hn
    exact (not_lt_of_ge (mul_nonneg hAv.le (le_of_not_gt hn))) hvL
  · intro hn
    have hAv : 0<A v := by
      by_contra h0
      exact (not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos (le_of_not_gt h0) hn.le)) hvL
    have hAu := hconst.mpr hAv
    exact (mul_pos_iff_of_pos_left hAu).mp huR

theorem two_positive_seams (A B : ℝ → ℝ) (hA : Continuous A)
    (a b c e : ℝ) (ha : 0<a) (hab : a<b) (hbc : b<c) (hce : c<e) (he : e<1)
    (roots : ∀ r∈Icc (0:ℝ) 1, A r=0 ↔ r=a ∨ r=b ∨ r=c ∨ r=e)
    (haC : OrientedCross A a (B a)) (hbC : OrientedCross A b (B b))
    (hcC : OrientedCross A c (B c)) (heC : OrientedCross A e (B e)) :
    ∃ r s, 0<r ∧ r<s ∧ s<1 ∧
      OrientedCross A r (B r) ∧ OrientedCross A s (B s) ∧
      ∀ t∈Icc (0:ℝ) 1, (A t=0 ∧ 0<B t) ↔ t=r ∨ t=s := by
  have hnab (t : ℝ) (ht : t∈Ioo a b) : A t≠0 := by
    intro hz
    have hroot := (roots t ⟨by linarith [ht.1],by linarith [ht.2]⟩).mp hz
    rcases hroot with h|h|h|h <;> linarith [ht.1,ht.2]
  have hnbc (t : ℝ) (ht : t∈Ioo b c) : A t≠0 := by
    intro hz
    have hroot := (roots t ⟨by linarith [ht.1],by linarith [ht.2]⟩).mp hz
    rcases hroot with h|h|h|h <;> linarith [ht.1,ht.2]
  have hnce (t : ℝ) (ht : t∈Ioo c e) : A t≠0 := by
    intro hz
    have hroot := (roots t ⟨by linarith [ht.1],by linarith [ht.2]⟩).mp hz
    rcases hroot with h|h|h|h <;> linarith [ht.1,ht.2]
  have Hab := adjacent_cross_opposite A hA a b _ _ hab hnab haC hbC
  have Hbc := adjacent_cross_opposite A hA b c _ _ hbc hnbc hbC hcC
  have Hce := adjacent_cross_opposite A hA c e _ _ hce hnce hcC heC
  have ha0 : A a=0 := (roots a ⟨ha.le,by linarith⟩).2 (Or.inl rfl)
  have hb0 : A b=0 := (roots b ⟨by linarith,by linarith⟩).2 (Or.inr (Or.inl rfl))
  have hc0 : A c=0 := (roots c ⟨by linarith,by linarith⟩).2 (Or.inr (Or.inr (Or.inl rfl)))
  have he0 : A e=0 := (roots e ⟨by linarith,he.le⟩).2 (Or.inr (Or.inr (Or.inr rfl)))
  by_cases hpa : 0<B a
  · have hnb := Hab.mp hpa
    have hpc : 0<B c := by
      by_contra hh
      have hcneg : B c<0 := lt_of_le_of_ne (le_of_not_gt hh) hcC.1
      linarith [Hbc.mpr hcneg]
    have hne := Hce.mp hpc
    refine ⟨a,c,ha,hab.trans hbc,hce.trans he,haC,hcC,?_⟩
    intro t ht
    constructor
    · rintro ⟨hz,hp⟩
      rcases (roots t ht).mp hz with rfl|rfl|rfl|rfl
      · exact Or.inl rfl
      · linarith
      · exact Or.inr rfl
      · linarith
    · rintro (rfl|rfl)
      · exact ⟨ha0,hpa⟩
      · exact ⟨hc0,hpc⟩
  · have hna : B a<0 := lt_of_le_of_ne (le_of_not_gt hpa) haC.1
    have hpb : 0<B b := by
      by_contra hh
      have hbneg : B b<0 := lt_of_le_of_ne (le_of_not_gt hh) hbC.1
      linarith [Hab.mpr hbneg]
    have hnc := Hbc.mp hpb
    have hpe : 0<B e := by
      by_contra hh
      have heneg : B e<0 := lt_of_le_of_ne (le_of_not_gt hh) heC.1
      linarith [Hce.mpr heneg]
    refine ⟨b,e,ha.trans hab,hbc.trans hce,he,hbC,heC,?_⟩
    intro t ht
    constructor
    · rintro ⟨hz,hp⟩
      rcases (roots t ht).mp hz with rfl|rfl|rfl|rfl
      · linarith
      · exact Or.inl rfl
      · linarith
      · exact Or.inr rfl
    · rintro (rfl|rfl)
      · exact ⟨hb0,hpb⟩
      · exact ⟨he0,hpe⟩

end
end MultiplicationBudget.AEndWinding
