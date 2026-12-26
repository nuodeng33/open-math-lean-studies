import SixRadius
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic
namespace ChapterSixVolume
noncomputable section

/-- Original SIX-VOLUME maximum argument: if the three certified choices
fail, the genuine exceptional region has exactly the three strict
inequalities of the paper. This theorem does not assume a spurious
stronger integer condition. Each premise corresponds to a distinct
actual signed-box/cone proof obligation. -/
theorem six_miss_reduction (Z gamma Delta Lambda : ℝ) (hg : gamma≠0)
    (houter1 : let r:=max (Z/(68/5)) (|gamma| ^(2/3:ℝ))
               let z:=max r (max (Real.sqrt |Lambda/gamma|/57) (|Delta/gamma|/(19/3)))
               z≠|Delta/gamma|/(19/3))
    (houter2 : let r:=max (Z/(68/5)) (|gamma| ^(2/3:ℝ))
               let z:=max r (max (Real.sqrt |Lambda/gamma|/57) (|Delta/gamma|/(19/3)))
               z≠Real.sqrt |Lambda/gamma|/57)
    (hcentral : let r:=max (Z/(68/5)) (|gamma| ^(2/3:ℝ))
                let z:=max r (max (Real.sqrt |Lambda/gamma|/57) (|Delta/gamma|/(19/3)))
                z≠|gamma| ^(2/3:ℝ)) :
    Z>(68/5)*|gamma| ^(2/3:ℝ) ∧
    |Delta| <(19/3)*|gamma| *(Z/(68/5)) ∧
    |Lambda| <57^2*|gamma| *(Z/(68/5))^2 := by
  let r := max (Z/(68/5)) (|gamma| ^(2/3:ℝ))
  let q := Real.sqrt |Lambda/gamma|/57
  let d := |Delta/gamma|/(19/3)
  let z := max r (max q d)
  have hq : q<z := lt_of_le_of_ne ((le_max_left q d).trans (le_max_right r (max q d))) (Ne.symm houter2)
  have hd : d<z := lt_of_le_of_ne ((le_max_right q d).trans (le_max_right r (max q d))) (Ne.symm houter1)
  have hy : |gamma| ^(2/3:ℝ)<z := lt_of_le_of_ne ((le_max_right _ _).trans (le_max_left r (max q d))) (Ne.symm hcentral)
  have hz : z=Z/(68/5) := by
    have hm : max q d < z := max_lt hq hd
    have hr : r=z := by
      rcases le_total r (max q d) with h|h
      · have hh : z=max q d := max_eq_right h
        linarith
      · exact (max_eq_left h).symm
    rcases le_total (Z/(68/5)) (|gamma| ^(2/3:ℝ)) with h|h
    · have hh : r=|gamma| ^(2/3:ℝ):=max_eq_right h
      linarith
    · exact hr.symm.trans (max_eq_left h)
  have hgp : 0 < |gamma| := abs_pos.mpr hg
  have hz0 : 0≤Z/(68/5) := (Real.rpow_nonneg (abs_nonneg _) _).trans (by rw [←hz]; exact hy.le)
  rw [hz] at hq hd hy
  constructor
  · linarith
  constructor
  · dsimp [d] at hd
    rw [abs_div] at hd
    have hh := (div_lt_iff₀ (by norm_num:(0:ℝ)<19/3)).mp hd
    have hh' := (div_lt_iff₀ hgp).mp hh
    linarith
  · dsimp [q] at hq
    have hh := (div_lt_iff₀ (by norm_num:(0:ℝ)<57)).mp hq
    have hh0 : 0≤Real.sqrt |Lambda/gamma| := Real.sqrt_nonneg _
    have hh2 : (Real.sqrt |Lambda/gamma|)^2<(Z/(68/5)*57)^2 :=
      (pow_lt_pow_left₀ hh hh0 (by norm_num : (2:ℕ)≠0))
    rw [Real.sq_sqrt (abs_nonneg _),abs_div] at hh2
    have h := (div_lt_iff₀ hgp).mp hh2
    nlinarith

/-- If the 24 original coefficients are in the unit cube and 50|gamma|≥1,
the weighted radius is at most 1, contrary to the first miss condition. -/
theorem six_miss_t_small (gamma : ℝ) (z : SixData)
    (hc : (∀ i, |z.1 i|≤1) ∧ (∀ i, |z.2 i|≤1))
    (hg : gamma≠0)
    (hmiss : sixRadius (50*|gamma|) z>(68/5)*|gamma| ^(2/3:ℝ)) :
    0<50*|gamma| ∧ 50*|gamma|<1 := by
  have hg0 := abs_pos.mpr hg
  have ht : 0<50*|gamma| := by positivity
  refine ⟨ht,?_⟩
  by_contra! h
  have hR : sixRadius (50*|gamma|) z≤1 := by
    have he : z∈sixRadiusEvent (50*|gamma|) 1 := by
      constructor
      · intro i
        simpa using hc.1 i
      · intro i
        simp only [one_pow,mul_one]
        exact (hc.2 i).trans h
    rw [←sixRadius_event ht (by norm_num : (0:ℝ)≤1)] at he
    exact he
  have hγ : 1/50≤|gamma| := by linarith
  have hD : 1<(68/5:ℝ)*(1/50:ℝ)^(2/3:ℝ) := by
    let a : ℝ := (68/5)*(1/50:ℝ)^(2/3:ℝ)
    have ha : 0≤a := by dsimp [a]; positivity
    have hcube : a^3=(68/5:ℝ)^3*(1/50:ℝ)^2 := by
      dsimp [a]
      rw [mul_pow,←Real.rpow_natCast ((1/50:ℝ)^(2/3:ℝ)) 3,←Real.rpow_mul (by norm_num : (0:ℝ)≤1/50)]
      rw [show (2/3:ℝ)*((3:ℕ):ℝ)=2 by norm_num]
      change (68/5:ℝ)^3*(1/50:ℝ)^((2:ℕ):ℝ)=(68/5:ℝ)^3*(1/50:ℝ)^(2:ℕ)
      rw [Real.rpow_natCast]
    have hh : (1:ℝ)^3<a^3 := by rw [hcube]; norm_num
    exact (pow_lt_pow_iff_left₀ (by norm_num) ha (by norm_num : (3:ℕ)≠0)).mp hh
  have hD' : (68/5:ℝ)*(1/50:ℝ)^(2/3:ℝ)≤(68/5)*|gamma| ^(2/3:ℝ) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by norm_num) hγ (by norm_num)) (by norm_num)
  linarith


#print axioms six_miss_reduction
#print axioms six_miss_t_small
end
end ChapterSixVolume
