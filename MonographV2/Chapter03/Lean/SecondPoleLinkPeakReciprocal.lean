import SecondPoleLinkCubicOriginal
import SecondOriginalPoleBounds

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial OrderedB BRowBridge MultiplicationBudget.StagesB
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

variable {R : Type} [CommRing R] [Nontrivial R]

theorem peak_reciprocal_last (g : Grade R) {Y T : R[X]} (hy : Centered Y 32) (ht : Centered T 12)
    (hY : g.Good Y) (hT : g.Good T) (hV : g.Good (vOf Y T)) (hW : g.Good (wOf Y T)) :
    let Q := Y/ₘT
    let V := vOf Y T
    let U := wbar V (wOf Y T)
    g.Good (shiftR3 Q V U) := by
  let Q := Y/ₘT
  let V := vOf Y T
  let W := wOf Y T
  let U := wbar V W
  have hU : g.Good U := by
    have h2 : g.pure 2 (V.coeff 6-W.coeff 2) := by
      rw [sub_eq_add_neg]
      exact g.add (g.period (by decide) (hV 6)) (g.neg (hW 2))
    have h1 : g.pure 1 (V.coeff 5-W.coeff 1) := by
      rw [sub_eq_add_neg]
      exact g.add (g.period (by decide) (hV 5)) (g.neg (hW 1))
    exact g.good_add (g.good_add (g.high (by decide)) (g.mono h2))
      (by simpa only [pow_one] using g.mono h1)
  have hQ : g.Good Q := (g.good_div_mod Y T hY hT ht.monic (by rw [ht.degree])).1
  have hv : Centered V 8 := v_top hy ht
  have h8 : V.natDegree%4=0 := by rw [hv.degree]
  have h0 := g.good_div_mod Q V hQ hV hv.monic h8
  have h1 := g.good_div_mod (U*shiftH0 Q V) V (g.good_mul hU h0.1) hV hv.monic h8
  have h2 := g.good_div_mod (U*shiftH1 Q V U) V (g.good_mul hU h1.1) hV hv.monic h8
  exact (g.good_div_mod (U*shiftH2 Q V U) V (g.good_mul hU h2.1) hV hv.monic h8).2


theorem peak_reciprocal [Algebra ℚ R] {Y : R[X]} (hy : Centered Y 32) (w : RowInput R)
    (j : ℕ) (hj : 4<j ∨ j=3) :
    let T := sectionT Y w
    let Q := Y/ₘT
    let V := vOf Y T
    let U := wbar V (wOf Y T)
    (secS Y {w with c:=0,s:=0,r:=0,u:=0}).coeff j=
      (shiftR0 Q V).coeff j+w.x*(shiftR1 Q V U).coeff j+
      w.x^2*(shiftR2 Q V U).coeff j+w.x^3*(shiftR3 Q V U).coeff j := by
  let z := {w with t:=0,c:=0,s:=0,r:=0,u:=0}
  let T := sectionT Y w
  let Q := Y/ₘT
  let V := vOf Y T
  let U := wbar V (wOf Y T)
  have ht : Centered T 12 := section_center Y w
  have hQ : Centered Q 20 := div_centered hy ht (by decide) (by decide)
  have hv : Centered V 8 := v_top hy ht
  have hu : Centered U 4 := wbar_top _ _
  have hq : secQuot Y z=Q := by
    change Y/ₘ(T+C 0*wOf Y T+C 0*X^2+C 0*X+C 0)=Y/ₘT
    simp only [map_zero,zero_mul,add_zero]
  have hc : secC Y z=V-C w.x*U := by
    change V-(C w.x*U+C 0)=V-C w.x*U
    rw [map_zero,add_zero]
  dsimp only
  rw [erase_t hy w j hj,secS,hq,hc,variable_octic_high hQ.degree.le hv hu w.x j hj]



variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)

theorem peak_corrected_bound (x s r f g J n m a b c u : K)
    (hf : v f=1) (hn : v n=1) (hm : v m≤1)
    (hJ : v J<1) (hg : v g<1) (hr : v r≤1)
    (ha : v a≤(max 1 (v x))^3)
    (hc : v c≤(max 1 (v x))^3)
    (hb : 1<v x → v b=v x^3)
    (e1 : a+f*u-x*s=0) (e2 : b+g*u-x*r=0)
    (e3 : c+J*u-x*(s*n+r*m)=0) :
    v x≤1 ∧ v u≤1 ∧ v (x*s)≤1 := by
  let Z := (max 1 (v x))^3
  have z : 1≤Z := one_le_pow₀ (le_max_left _ _)
  have px : v x≤Z := (le_max_right _ _).trans (le_self_pow₀ (le_max_left _ _) (by decide))
  have he : v (J-n*f)=1 := by
    have n0 : v (n*f)=1 := by rw [map_mul,hn,hf,one_mul]
    rw [v.map_sub_eq_of_lt_right (hJ.trans_eq n0.symm),n0]
  have km : v (x*r*m)≤Z := by
    rw [map_mul,map_mul]
    exact (mul_le_of_le_one_right zero_le hm).trans ((mul_le_of_le_one_right zero_le hr).trans px)
  have eu : (J-n*f)*u=n*a+x*r*m-c := by linear_combination e3-n*e1
  have hu : v u≤Z := by
    have kn : v (n*a)≤Z := by rw [map_mul,hn,one_mul];exact ha
    have k := v.map_sub_le (v.map_add_le kn km) hc
    rwa [←eu,map_mul,he,one_mul] at k
  have hx : v x≤1 := by
    by_contra! hx
    have hxr : v (x*r)<Z := by
      rw [map_mul]
      apply lt_of_le_of_lt (mul_le_of_le_one_right zero_le hr)
      rw [show Z=v x^3 by unfold Z;rw [max_eq_right hx.le]]
      simpa only [pow_one] using pow_lt_pow_right₀ hx (show 1<3 by decide)
    have hgu : v (g*u)<Z := by
      rw [map_mul]
      exact (mul_le_mul_of_nonneg_left hu zero_le).trans_lt
        (mul_lt_of_lt_one_left (zero_lt_one.trans_le z) hg)
    have k := v.map_sub_lt hxr hgu
    rw [show x*r-g*u=b by linear_combination -e2,hb hx] at k
    unfold Z at k
    rw [max_eq_right hx.le] at k
    exact (lt_irrefl _ k)
  have ez : Z=1 := by unfold Z;rw [max_eq_left hx,one_pow]
  rw [ez] at hu
  have k : v (f*u)≤1 := by rw [map_mul,hf,one_mul];exact hu
  exact ⟨hx,hu,by rw [←sub_eq_zero.mp e1];exact v.map_add_le (ha.trans_eq ez) k⟩

#print axioms peak_reciprocal_last
#print axioms peak_reciprocal
#print axioms peak_corrected_bound
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole
