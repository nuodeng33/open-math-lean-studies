import JetWords.Regions.Link11
import SevenWindowCorners
import SevenOriginalCoefficientSplit
import SevenConeConstants
import SevenRectangles
import JetWords.Regions.Link09
import JetWords.Regions.Link04

-- SevenCentralWindowBounds.lean
section
open Set
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 3000000

def sevenCentralRawBound (D i:ℕ) (b h:ℝ):ℝ:=
  b^(D+2-i)+∑ l∈sevenHigherRows D i,(Nat.choose l i:ℝ)*h^(l-i)*b^(D+2-l)

def sevenCentralRestBound (D i:ℕ) (h r:ℝ):ℝ:=
  (Nat.choose (D+2) i:ℝ)*(((D+1-i:ℕ):ℝ)*h^(D+2-i)+
    ((D+2-i:ℕ):ℝ)*|r| *h^(D+1-i))

theorem sevenCentralRawBound_nonneg (D i:ℕ) {b h:ℝ} (hb:0≤b) (hh:0≤h):
    0≤sevenCentralRawBound D i b h:=by
  unfold sevenCentralRawBound
  positivity

theorem sevenCentralRestBound_nonneg (D i:ℕ) {h:ℝ} (r:ℝ) (hh:0≤h):
    0≤sevenCentralRestBound D i h r:=by
  unfold sevenCentralRestBound
  positivity

theorem sevenCentralRawSum_abs (D i:ℕ) (v:ℕ→ℝ) (δ h b a:ℝ)
    (hi:i≤D) (hδ:|δ|≤h) (hb:0≤b) (ha:0≤a)
    (hv:∀ l,i≤l→l≤D→|v l|≤a*b^(D+2-l)):
    |sevenCentralRawSum D i v δ|≤a*sevenCentralRawBound D i b h:=by
  have hsum:|∑ l∈sevenHigherRows D i,v l*(Nat.choose l i:ℝ)*δ^(l-i)|≤
      ∑ l∈sevenHigherRows D i,a*((Nat.choose l i:ℝ)*h^(l-i)*b^(D+2-l)):=by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    apply Finset.sum_le_sum
    intro l hl
    have hli:i≤l:=(Finset.mem_filter.mp hl).2.le
    have hlD:l≤D:=Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hl).1)
    rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : 0≤(Nat.choose l i:ℝ)),abs_pow]
    have hx:=mul_le_mul
      (mul_le_mul_of_nonneg_right (hv l hli hlD) (by positivity : 0≤(Nat.choose l i:ℝ)))
      (pow_le_pow_left₀ (abs_nonneg δ) hδ (l-i)) (pow_nonneg (abs_nonneg δ) _)
      (by positivity : 0≤a*b^(D+2-l)*(Nat.choose l i:ℝ))
    calc
      _≤a*b^(D+2-l)*(Nat.choose l i:ℝ)*h^(l-i):=hx
      _=_:=by ring
  unfold sevenCentralRawSum sevenCentralRawBound
  rw [mul_add,Finset.mul_sum]
  exact (abs_add_le _ _).trans (add_le_add (hv i le_rfl hi) hsum)

theorem sevenCentralShiftRest_abs (D i:ℕ) (δ h r:ℝ) (hδ:|δ|≤h):
    |sevenCentralShiftRest D i δ r|≤sevenCentralRestBound D i h r:=by
  unfold sevenCentralShiftRest sevenCentralRestBound
  rw [abs_mul,abs_of_nonneg (by positivity : 0≤(Nat.choose (D+2) i:ℝ))]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul,abs_neg,abs_of_nonneg (by positivity : 0≤((D+1-i:ℕ):ℝ)),abs_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg δ) hδ _) (by positivity)
  · rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : 0≤((D+2-i:ℕ):ℝ)),abs_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg δ) hδ _)
      (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg r))

/-- The original non-row40 even p/e enclosure, with the signed constant
retained and only the remaining terms majorized. -/
theorem sevenCentralEvenWindowAbs (D i:ℕ) (v:ℕ→ℝ) (δ h b r:ℝ)
    (hi:i≤D) (hδ:|δ|≤h) (hb:0≤b)
    (hv:∀ l,i≤l→l≤D→|v l|≤b^(D+2-l)):
    |(sevenCentralRawSum D i v δ+sevenCentralShiftRest D i δ r+
       sevenCentralShiftConst D i r)-sevenCentralShiftConst D i r|≤
       sevenCentralRawBound D i b h+sevenCentralRestBound D i h r:=by
  have ha:=sevenCentralRawSum_abs D i v δ h b 1 hi hδ hb (by norm_num)
    (fun l hl hD=>by simpa only [one_mul] using hv l hl hD)
  rw [one_mul] at ha
  rw [show sevenCentralRawSum D i v δ+sevenCentralShiftRest D i δ r+
      sevenCentralShiftConst D i r-sevenCentralShiftConst D i r=
      sevenCentralRawSum D i v δ+sevenCentralShiftRest D i δ r by ring]
  exact (abs_add_le _ _).trans (add_le_add ha (sevenCentralShiftRest_abs D i δ h r hδ))

/-- Exact original odd window, including the separate signed constant
times scale midpoint and the independent xi radius. -/
theorem sevenCentralOddWindowAbs (D i:ℕ) (v:ℕ→ℝ) (δ h b r F a a0 a1 ξ E:ℝ)
    (hi:i≤D) (hδ:|δ|≤h) (hb:0≤b) (hF:0≤F) (ha0:0≤a0)
    (ha:a∈Icc a0 a1) (hξ:|ξ|≤E)
    (hv:∀ l,i≤l→l≤D→|v l|≤F*a1*b^(D+2-l)):
    |(sevenCentralRawSum D i v δ+
      a*(sevenCentralShiftRest D i δ r+sevenCentralShiftConst D i r)+
      ξ*(Nat.choose (D+1) i:ℝ)*δ^(D+1-i))-
        sevenCentralShiftConst D i r*((a0+a1)/2)|≤
      F*a1*sevenCentralRawBound D i b h+
      a1*sevenCentralRestBound D i h r+
      |sevenCentralShiftConst D i r| *(a1-a0)/2+
      (Nat.choose (D+1) i:ℝ)*h^(D+1-i)*E:=by
  have hah:0≤a:=ha0.trans ha.1
  have ha1:0≤a1:=hah.trans ha.2
  have hE:0≤E:=(abs_nonneg _).trans hξ
  have hv':=sevenCentralRawSum_abs D i v δ h b (F*a1) hi hδ hb (mul_nonneg hF ha1) hv
  have hr:|a*sevenCentralShiftRest D i δ r|≤a1*sevenCentralRestBound D i h r:=by
    rw [abs_mul,abs_of_nonneg hah]
    exact mul_le_mul ha.2 (sevenCentralShiftRest_abs D i δ h r hδ)
      (abs_nonneg _) ha1
  have hc:|sevenCentralShiftConst D i r*(a-(a0+a1)/2)|≤
      |sevenCentralShiftConst D i r| *(a1-a0)/2:=by
    rw [abs_mul,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (midpoint_enclosure ha) (abs_nonneg _)
  have hx:|ξ*(Nat.choose (D+1) i:ℝ)*δ^(D+1-i)|≤
      (Nat.choose (D+1) i:ℝ)*h^(D+1-i)*E:=by
    rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : 0≤(Nat.choose (D+1) i:ℝ)),abs_pow]
    have hm:=mul_le_mul (mul_le_mul_of_nonneg_right hξ (by positivity : 0≤(Nat.choose (D+1) i:ℝ)))
      (pow_le_pow_left₀ (abs_nonneg δ) hδ (D+1-i)) (pow_nonneg (abs_nonneg δ) (D+1-i))
      (by positivity : 0≤E*(Nat.choose (D+1) i:ℝ))
    calc
      _≤E*(Nat.choose (D+1) i:ℝ)*h^(D+1-i):=hm
      _=_:=by ring
  rw [show sevenCentralRawSum D i v δ+
      a*(sevenCentralShiftRest D i δ r+sevenCentralShiftConst D i r)+
      ξ*(Nat.choose (D+1) i:ℝ)*δ^(D+1-i)-
      sevenCentralShiftConst D i r*((a0+a1)/2)=
      ((sevenCentralRawSum D i v δ+a*sevenCentralShiftRest D i δ r)+
        sevenCentralShiftConst D i r*(a-(a0+a1)/2))+
      ξ*(Nat.choose (D+1) i:ℝ)*δ^(D+1-i) by ring]
  exact (abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hv' hr)) hc)) hx)

#print axioms sevenCentralEvenWindowAbs
#print axioms sevenCentralOddWindowAbs
end
end ChapterSixVolume
end

-- SevenCertifiedGood43Volume.lean
section
open MeasureTheory Set
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 1500000

/-- The actual original certified measurable subset of the real 43
free coefficients. The four free coefficients are completely
unrestricted in their original unit-cube distribution. -/
def originalCertifiedGood43 : Set (Fin 43→ℝ) :=
  sevenOriginalPhysicalSplit ⁻¹' (originalCertifiedGood ×ˢ univ)

theorem originalCertifiedGood43_measurable : MeasurableSet originalCertifiedGood43 :=
  (originalCertifiedGood_measurable.prod MeasurableSet.univ).preimage sevenOriginalPhysicalSplit.measurable

/-- Exact equality with the jointly measured 37+2 original coordinates;
the four free physical coordinates have probability one. -/
theorem originalCertifiedGood43_measure_exact : (cubeLaw (Fin 43)) originalCertifiedGood43 =
    ((cubeLaw (Fin 37)).prod (cubeLaw (Fin 2))) originalCertifiedGood := by
  unfold originalCertifiedGood43
  rw [sevenOriginalPhysicalSplit_preserving.measure_preimage
    (originalCertifiedGood_measurable.prod MeasurableSet.univ).nullMeasurableSet,
    Measure.prod_prod,measure_univ,mul_one]

/-- Unconditional probability lower bound on the actual original full
coefficient cube for the explicitly certified measurable subset. The
remaining real circuit implication is separate, and cannot be inferred
from measure alone. -/
theorem originalCertifiedGood43_volume_strict :
    (982722/1000000:ℝ)<((cubeLaw (Fin 43)) originalCertifiedGood43).toReal := by
  rw [originalCertifiedGood43_measure_exact]
  exact originalCertifiedGood_volume_strict

#print axioms originalCertifiedGood43_measurable
#print axioms originalCertifiedGood43_measure_exact
#print axioms originalCertifiedGood43_volume_strict
end
end ChapterSixVolume
end

-- SevenConeShiftedAnalytic.lean
section
open Polynomial
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 4000000

def sevenConeSumR (i D:ℕ):ℝ:=
  ∑ l∈Finset.Icc i D,(Nat.choose l i:ℝ)/22^(l-i)

private theorem foldl_add_map_sum {α:Type*} (f:α→ℚ) (l:List α) (a:ℚ):
    l.foldl (fun x j=>x+f j) a=a+(l.map f).sum:=by
  induction l generalizing a with
  | nil=>simp
  | cons j l ih=>simp only [List.foldl_cons,List.map_cons,List.sum_cons,ih];ring

theorem sevenConeSum_cast (i D:ℕ):
    (coneSum i D:ℝ)=sevenConeSumR i D:=by
  unfold coneSum sevenConeSumR
  let L:=(List.range (D+1)).filter (fun k=>i≤k)
  have hn:L.Nodup:=by dsimp [L];exact List.Nodup.filter _ List.nodup_range
  have he:L.toFinset=Finset.Icc i D:=by
    ext j
    simp [L]
    omega
  change ((L.foldl (fun (x:ℚ) (k:ℕ)=>x+(Nat.choose k i:ℚ)/22^(k-i)) (0:ℚ):ℚ):ℝ)=_
  rw [foldl_add_map_sum,zero_add,←List.sum_toFinset _ hn,he,Rat.cast_sum]
  simp only [Rat.cast_div,Rat.cast_natCast,Rat.cast_pow,Rat.cast_ofNat]

theorem sevenCentralRawBound_cone (D i:ℕ) (d:ℝ) (hi:i≤D):
    sevenCentralRawBound D i d (d/22)=d^(D+2-i)*sevenConeSumR i D:=by
  have hset:Finset.Icc i D=insert i (sevenHigherRows D i):=by
    ext j
    simp [sevenHigherRows]
    omega
  have hnot:i∉sevenHigherRows D i:=by simp [sevenHigherRows]
  unfold sevenCentralRawBound sevenConeSumR
  rw [hset,Finset.sum_insert hnot]
  simp only [Nat.choose_self,Nat.cast_one,Nat.sub_self,pow_zero,div_one]
  rw [mul_add,mul_one,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro l hl
  have hil:i≤l:=(Finset.mem_filter.mp hl).2.le
  have hlD:l≤D:=Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hl).1)
  have hp:d^(l-i)*d^(D+2-l)=d^(D+2-i):=by
    rw [←pow_add];congr 1;omega
  rw [div_pow]
  calc
    _=(Nat.choose l i:ℝ)/22^(l-i)*(d^(l-i)*d^(D+2-l)):=by ring
    _=_:=by rw [hp];ring

def sevenShiftBR (j:ℕ) (d a b:ℝ):ℝ:=
  let i:=j/2
  if j%2=0 then d^(22-i)*(sevenConeSumR i 20+((21-i:ℕ):ℝ)*(Nat.choose 22 i:ℝ)/22^(22-i))
  else d^(20-i)*(a*sevenConeSumR i 18+((19-i:ℕ):ℝ)*(Nat.choose 20 i:ℝ)/22^(20-i))+
    b*(Nat.choose 19 i:ℝ)*(d/22)^(19-i)

theorem sevenShiftBR_cast (j:ℕ) (d a b:ℚ):
    (shiftedBound j d a b:ℝ)=sevenShiftBR j d a b:=by
  by_cases h:j%2=0
  · norm_num [shiftedBound,sevenShiftBR,h,Rat.cast_mul,Rat.cast_pow,Rat.cast_add,
      Rat.cast_div,Rat.cast_natCast,sevenConeSum_cast]
  · norm_num [shiftedBound,sevenShiftBR,h,Rat.cast_mul,Rat.cast_pow,Rat.cast_add,
      Rat.cast_div,Rat.cast_natCast,sevenConeSum_cast]

/-- Original translated coefficient bound for the weighted physical
raw rows, including the full signed high-degree correction. -/
theorem sevenTranslatedBlock_weighted_abs (D i:ℕ) (v:ℕ→ℝ) (c ξ d A b:ℝ)
    (hi:i≤D) (hd:0≤d) (hA:0≤A) (hc:|c|≤d/22) (hξ:|ξ|≤b)
    (hv:∀ l,i≤l→l≤D→|v l|≤A*d^(D+2-l)):
    |(sevenTranslatedBlock D v 1 c ξ).coeff i|≤
      A*d^(D+2-i)*sevenConeSumR i D+
      d^(D+2-i)*((D+1-i:ℕ):ℝ)*(Nat.choose (D+2) i:ℝ)/22^(D+2-i)+
      b*(Nat.choose (D+1) i:ℝ)*(d/22)^(D+1-i):=by
  have hraw:=sevenCentralRawSum_abs D i v (-c) (d/22) d A hi (by simpa only [abs_neg] using hc) hd hA hv
  rw [sevenCentralRawBound_cone D i d hi,←mul_assoc] at hraw
  have htop:|((D+1-i:ℕ):ℝ)*(Nat.choose (D+2) i:ℝ)*(-c)^(D+2-i)|≤
      d^(D+2-i)*((D+1-i:ℕ):ℝ)*(Nat.choose (D+2) i:ℝ)/22^(D+2-i):=by
    rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : 0≤((D+1-i:ℕ):ℝ)),
      abs_of_nonneg (by positivity : 0≤(Nat.choose (D+2) i:ℝ)),abs_pow,abs_neg]
    have hp:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg c) hc (D+2-i))
      (by positivity : 0≤((D+1-i:ℕ):ℝ)*(Nat.choose (D+2) i:ℝ))
    refine hp.trans_eq ?_
    rw [div_pow]
    ring
  have hb:0≤b:=(abs_nonneg _).trans hξ
  have hdel:|ξ*(Nat.choose (D+1) i:ℝ)*(-c)^(D+1-i)|≤
      b*(Nat.choose (D+1) i:ℝ)*(d/22)^(D+1-i):=by
    rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : 0≤(Nat.choose (D+1) i:ℝ)),abs_pow,abs_neg]
    exact mul_le_mul (mul_le_mul_of_nonneg_right hξ (by positivity))
      (pow_le_pow_left₀ (abs_nonneg c) hc _) (pow_nonneg (abs_nonneg c) _) (by positivity)
  rw [sevenTranslatedBlock_coeff _ _ _ _ _ _ hi]
  unfold sevenTranslatedShift
  simp only [one_mul]
  have he:v i+((∑ l∈sevenHigherRows D i,v l*(Nat.choose l i:ℝ)*(-c)^(l-i))-
      ((D+1-i:ℕ):ℝ)*(Nat.choose (D+2) i:ℝ)*(-c)^(D+2-i)+
      ξ*(Nat.choose (D+1) i:ℝ)*(-c)^(D+1-i))=
      (sevenCentralRawSum D i v (-c)-((D+1-i:ℕ):ℝ)*(Nat.choose (D+2) i:ℝ)*(-c)^(D+2-i))+
      ξ*(Nat.choose (D+1) i:ℝ)*(-c)^(D+1-i):=by unfold sevenCentralRawSum;ring
  rw [he]
  exact (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add hraw htop)) hdel)

/-- The actual physical normalized slot of each of the 36 original
rows is bounded by the exact rational-check expression B_j, with the
genuine divided odd coefficients rather than an unscaled substitute. -/
theorem sevenPhysicalSlot_shiftBR (y:ℕ→ℝ) (c γ Δ d A b:ℝ)
    (hγ:γ≠0) (hd:0≤d) (hA:0≤A) (hc:|c|≤d/22) (hΩ:|Δ/γ|≤b)
    (hE:∀ l,3≤l→l≤20→|y (2*l)|≤d^(22-l))
    (hO:∀ l,1≤l→l≤18→|y (2*l+1)/γ|≤A*d^(20-l))
    (j:Fin 36):
    |sevenPhysicalSlot y c γ Δ (sevenGraphActiveIndex j)|≤
      sevenShiftBR (sevenGraphActiveIndex j) d A b:=by
  let k:=sevenGraphActiveIndex j
  rcases sevenGraphActiveIndex_cases j with he|ho
  · have hp:k%2=0:=he.1
    have hi:k/2≤20:=he.2.2
    have h:=sevenTranslatedBlock_weighted_abs 20 (k/2) (fun l=>y (2*l)) c 0 d 1 0
      hi hd (by norm_num) hc (by norm_num)
      (fun l h1 h2=>by simpa only [one_mul] using hE l (he.2.1.trans h1) h2)
    simp only [sevenPhysicalSlot,sevenPhysicalEvenBlock,sevenShiftBR,
      show sevenGraphActiveIndex j=k by rfl,hp,ite_true]
    norm_num only [Nat.reduceAdd,one_mul,zero_mul,add_zero] at h
    refine h.trans_eq ?_
    ring
  · have hp:¬k%2=0:=by omega
    have hi:k/2≤18:=ho.2.2
    have hs:=sevenTranslatedBlock_scalar 18 (fun l=>y (2*l+1)) γ c Δ γ⁻¹
    have hv:(fun l=>γ⁻¹*y (2*l+1))=(fun l=>y (2*l+1)/γ):=by
      funext l;ring
    rw [hv,inv_mul_cancel₀ hγ,show γ⁻¹*Δ=Δ/γ by ring] at hs
    have hcoef:(sevenPhysicalOddBlock y c γ Δ).coeff (k/2)/γ=
        (sevenTranslatedBlock 18 (fun l=>y (2*l+1)/γ) 1 c (Δ/γ)).coeff (k/2):=by
      rw [hs,coeff_C_mul,sevenPhysicalOddBlock]
      ring
    simp only [sevenPhysicalSlot,sevenShiftBR,show sevenGraphActiveIndex j=k by rfl,ite_eq_right hp,hcoef]
    have h:=sevenTranslatedBlock_weighted_abs 18 (k/2) (fun l=>y (2*l+1)/γ) c (Δ/γ) d A b
      hi hd hA hc hΩ (fun l h1 h2=>hO l (ho.2.1.trans h1) h2)
    norm_num only [Nat.reduceAdd] at h
    refine h.trans_eq ?_
    ring

#print axioms sevenShiftBR_cast
#print axioms sevenPhysicalSlot_shiftBR
end
end ChapterSixVolume
end

-- SevenCentralWindowSpecification.lean
section
open Polynomial Set
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 4000000

def sevenWindowFourLo (a b c d:ℝ):ℝ:=min (min (a*c) (a*d)) (min (b*c) (b*d))
def sevenWindowFourHi (a b c d:ℝ):ℝ:=max (max (a*c) (a*d)) (max (b*c) (b*d))
def sevenWindowRhoLo (R:SevenRect) (s0 s1:ℝ):ℝ:=
  sevenWindowFourLo (-R.dhi/22) (-R.dlo/22) (s0^2) (s1^2)
def sevenWindowRhoHi (R:SevenRect) (s0 s1:ℝ):ℝ:=
  sevenWindowFourHi (-R.dhi/22) (-R.dlo/22) (s0^2) (s1^2)
def sevenWindowRaw40Lo (R:SevenRect) (s0 s1:ℝ):ℝ:=
  sevenWindowFourLo R.plo R.phi ((159/100:ℝ)^2*s0^4) ((159/100:ℝ)^2*s1^4)
def sevenWindowRaw40Hi (R:SevenRect) (s0 s1:ℝ):ℝ:=
  sevenWindowFourHi R.plo R.phi ((159/100:ℝ)^2*s0^4) ((159/100:ℝ)^2*s1^4)
def sevenWindowH (R:SevenRect) (s0 s1 r:ℝ):ℝ:=
  max |sevenWindowRhoLo R s0 s1-r| |sevenWindowRhoHi R s0 s1-r|
def sevenWindowR (R:SevenRect):ℝ:=
  (sevenWindowRhoLo R R.slo R.shi+sevenWindowRhoHi R R.slo R.shi)/2

/-- Exact original physical central scale-row majorants. -/
theorem sevenCentralEvenRaw_bound (s s1:ℝ) (y:ℕ→ℝ) (j:ℕ)
    (h0:0≤s) (hs:s≤s1) (hj:j≤20)
    (hy:|y (2*j)|≤(159/100:ℝ)^(22-j)):
    |sevenCentralScaledEvenRaw s y j|≤((159/100:ℝ)*s1^2)^(22-j):=by
  unfold sevenCentralScaledEvenRaw
  rw [abs_mul,abs_of_nonneg (pow_nonneg h0 _)]
  have h:=mul_le_mul (pow_le_pow_left₀ h0 hs (44-2*j)) hy (abs_nonneg _) (pow_nonneg (h0.trans hs) _)
  refine h.trans_eq ?_
  rw [show 44-2*j=2*(22-j) by omega,pow_mul,mul_pow]
  ring

theorem sevenCentralOddRaw_bound (s s1 γ:ℝ) (y:ℕ→ℝ) (j:ℕ)
    (h0:0≤s) (hs:s≤s1) (hj:j≤18) (hγ:|γ|=1)
    (hy:|y (2*j+1)|≤2*(159/100:ℝ)^(20-j)):
    |sevenCentralScaledOddRaw s γ y j|≤2*s1^3*((159/100:ℝ)*s1^2)^(20-j):=by
  unfold sevenCentralScaledOddRaw
  rw [abs_div,hγ,div_one,abs_mul,abs_of_nonneg (pow_nonneg h0 _)]
  have h:=mul_le_mul (pow_le_pow_left₀ h0 hs (43-2*j)) hy (abs_nonneg _) (pow_nonneg (h0.trans hs) _)
  refine h.trans_eq ?_
  rw [show 43-2*j=3+2*(20-j) by omega,pow_add,pow_mul,mul_pow]
  ring

theorem sevenWindowRho_mem (R:SevenRect) (s s0 s1 d:ℝ)
    (h0:0≤s0) (hs:s∈Icc s0 s1) (hd:d∈Icc R.dlo R.dhi):
    -(d/22)*s^2∈Icc (sevenWindowRhoLo R s0 s1) (sevenWindowRhoHi R s0 s1):=by
  have hD:-(d/22)∈Icc (-R.dhi/22) (-R.dlo/22):=by
    exact ⟨by linarith [hd.2],by linarith [hd.1]⟩
  have hS:s^2∈Icc (s0^2) (s1^2):=
    ⟨pow_le_pow_left₀ h0 hs.1 _,pow_le_pow_left₀ (h0.trans hs.1) hs.2 _⟩
  exact corner_product_bounds hD hS

theorem sevenWindowRaw40_mem (R:SevenRect) (s s0 s1 Y40:ℝ)
    (h0:0≤s0) (hs:s∈Icc s0 s1) (hY:Y40/(159/100:ℝ)^2∈Icc R.plo R.phi):
    s^4*Y40∈Icc (sevenWindowRaw40Lo R s0 s1) (sevenWindowRaw40Hi R s0 s1):=by
  have hp:s^4∈Icc (s0^4) (s1^4):=
    ⟨pow_le_pow_left₀ h0 hs.1 _,pow_le_pow_left₀ (h0.trans hs.1) hs.2 _⟩
  have hS:(159/100:ℝ)^2*s^4∈Icc ((159/100:ℝ)^2*s0^4) ((159/100:ℝ)^2*s1^4):=
    ⟨mul_le_mul_of_nonneg_left hp.1 (by positivity),mul_le_mul_of_nonneg_left hp.2 (by positivity)⟩
  have h:=corner_product_bounds hY hS
  have he:Y40/(159/100:ℝ)^2*((159/100:ℝ)^2*s^4)=s^4*Y40:=by ring
  rw [he] at h
  exact h

def sevenWindowP (R:SevenRect) (s0 s1 r:ℝ) (j:Fin 38):ℝ:=
  @Fin.addCases 2 36 (fun _=>ℝ)
    (fun i=>if i=0 then (sevenWindowRhoLo R s0 s1+sevenWindowRhoHi R s0 s1)/2 else 0)
    (fun i=>
      let k:=sevenGraphActiveIndex i
      if k=40 then
        (sevenWindowRaw40Lo R s0 s1+sevenWindowRaw40Hi R s0 s1-
          231*(sevenWindowH R s0 s1 r)^2)/2+231*r^2
      else if k%2=0 then sevenCentralShiftConst 20 (k/2) r
      else sevenCentralShiftConst 18 (k/2) r*((s0^3+s1^3)/2)) j

def sevenWindowE (R:SevenRect) (s0 s1 r:ℝ) (j:Fin 38):ℝ:=
  @Fin.addCases 2 36 (fun _=>ℝ)
    (fun i=>if i=0 then (sevenWindowRhoHi R s0 s1-sevenWindowRhoLo R s0 s1)/2 else (23/100:ℝ)*s1^5)
    (fun i=>
      let k:=sevenGraphActiveIndex i
      let h:=sevenWindowH R s0 s1 r
      let b:ℝ:=(159/100)*s1^2
      if k=40 then
        (sevenWindowRaw40Hi R s0 s1-sevenWindowRaw40Lo R s0 s1+231*h^2)/2
      else if k%2=0 then sevenCentralRawBound 20 (k/2) b h+sevenCentralRestBound 20 (k/2) h r
      else 2*s1^3*sevenCentralRawBound 18 (k/2) b h+
        s1^3*sevenCentralRestBound 18 (k/2) h r+
        |sevenCentralShiftConst 18 (k/2) r| *(s1^3-s0^3)/2+
        (Nat.choose 19 (k/2):ℝ)*h^(19-k/2)*((23/100:ℝ)*s1^5)) j

/-- Fixed original translation r is an independent parameter, so this
covers both the full rectangle and each original endpoint slice. -/
theorem sevenWindowActual_bounds (R:SevenRect) (s s0 s1 r:ℝ)
    (y:ℕ→ℝ) (c γ Δ:ℝ)
    (h0:0≤s0) (hs:s∈Icc s0 s1) (hc:c=y 42/22) (hγ:|γ|=1)
    (hD:y 42∈Icc R.dlo R.dhi) (hY:y 40/(159/100:ℝ)^2∈Icc R.plo R.phi)
    (hΩ:|Δ/γ|≤23/100)
    (hE:∀ l,3≤l→l≤20→|y (2*l)|≤(159/100:ℝ)^(22-l))
    (hO:∀ l,1≤l→l≤18→|y (2*l+1)|≤2*(159/100:ℝ)^(20-l))
    (j:Fin 38):
    |sevenCentralOmegaTarget r c (Δ/γ) (sevenPhysicalSlots y c γ Δ) s j-sevenWindowP R s0 s1 r j|
      ≤sevenWindowE R s0 s1 r j:=by
  let ρ:ℝ:= -c*s^2
  let δ:ℝ:=-(c*s^2+r)
  let h:=sevenWindowH R s0 s1 r
  let b:ℝ:=(159/100)*s1^2
  have hs0:0≤s:=h0.trans hs.1
  have hs1:0≤s1:=hs0.trans hs.2
  have hg:γ≠0:=by intro e; simp [e] at hγ
  have hρ:ρ∈Icc (sevenWindowRhoLo R s0 s1) (sevenWindowRhoHi R s0 s1):=by
    dsimp [ρ]
    rw [hc]
    exact sevenWindowRho_mem R s s0 s1 (y 42) h0 hs hD
  have hδ:|δ|≤h:=by
    have he:δ=ρ-r:=by dsimp [δ,ρ];ring
    rw [he]
    exact fixed_translation_abs hρ
  have hξ:|(Δ/γ)*s^5|≤(23/100:ℝ)*s1^5:=by
    rw [abs_mul,abs_of_nonneg (pow_nonneg hs0 _)]
    exact mul_le_mul hΩ (pow_le_pow_left₀ hs0 hs.2 _) (pow_nonneg hs0 _) (by norm_num)
  refine @Fin.addCases 2 36 (fun q=>
    |sevenCentralOmegaTarget r c (Δ/γ) (sevenPhysicalSlots y c γ Δ) s q-
      sevenWindowP R s0 s1 r q|≤sevenWindowE R s0 s1 r q) ?_ ?_ j
  · intro i
    by_cases hi:i=0
    · simp only [sevenCentralOmegaTarget,sevenCentralOmegaVec,sevenWindowP,sevenWindowE,Fin.addCases_left,ite_eq_left hi]
      exact midpoint_enclosure hρ
    · simp only [sevenCentralOmegaTarget,sevenCentralOmegaVec,sevenWindowP,sevenWindowE,Fin.addCases_left,ite_eq_right hi,sub_zero]
      exact hξ
  · intro i
    let k:=sevenGraphActiveIndex i
    rcases sevenGraphActiveIndex_cases i with he|ho
    · have hk:k%2=0:=he.1
      have hkl:3≤k/2:=he.2.1
      have hkh:k/2≤20:=he.2.2
      have hf:=sevenCentralEvenTarget_physicalCoeffs s c γ Δ y
      have hd:(sevenCentralEvenTarget s (sevenPhysicalSlots y c γ Δ)).natDegree<22:=
        (sevenCentralBlock_degree _ _ _).trans_lt (by decide)
      by_cases h40:k=40
      · simp only [sevenCentralOmegaTarget,sevenCentralOmegaVec,Fin.addCases_right,sevenCentralOmegaRow,
          sevenWindowP,sevenWindowE,show sevenGraphActiveIndex i=k by rfl,ite_true,h40]
        have hf40:=sevenCentralRow40Formula (sevenCentralScaledEvenRaw s y) (c*s^2) r
          (sevenCentralEvenTarget s (sevenPhysicalSlots y c γ Δ)) hd hf
        rw [show (40:ℕ)/2=20 by decide] 
        have hv:sevenCentralScaledEvenRaw s y 20=s^4*y 40:=by norm_num [sevenCentralScaledEvenRaw]
        rw [show -c*s^2=-(c*s^2) by ring,hf40,hv]
        exact row40_window (sevenWindowRaw40_mem R s s0 s1 (y 40) h0 hs hY) hδ
      · simp only [sevenCentralOmegaTarget,sevenCentralOmegaVec,Fin.addCases_right,sevenCentralOmegaRow,
          sevenWindowP,sevenWindowE,show sevenGraphActiveIndex i=k by rfl,hk,ite_true,ite_eq_right h40,add_zero]
        rw [sevenCentralTranslatedRow 20 (k/2) 3 (sevenCentralScaledEvenRaw s y) 1 (c*s^2) 0 r
          (sevenCentralEvenTarget s (sevenPhysicalSlots y c γ Δ)) hkh hkl hd hf]
        simp only [one_mul,zero_mul,add_zero]
        have hv:∀ l,k/2≤l→l≤20→|sevenCentralScaledEvenRaw s y l|≤b^(22-l):=
          fun l hl hD=>sevenCentralEvenRaw_bound s s1 y l hs0 hs.2 hD (hE l (hkl.trans hl) hD)
        simpa only [add_assoc] using sevenCentralEvenWindowAbs 20 (k/2) (sevenCentralScaledEvenRaw s y) δ h b r hkh hδ (by dsimp [b];positivity) hv
    · have hk:¬k%2=0:=by omega
      have h40:k≠40:=by omega
      have hlo:1≤k/2:=ho.2.1
      have hhi:k/2≤18:=ho.2.2
      have hf:=sevenCentralOddTarget_physicalCoeffs s c γ Δ y hg
      have hd:(sevenCentralOddTarget s (sevenPhysicalSlots y c γ Δ)).natDegree<20:=
        (sevenCentralBlock_degree _ _ _).trans_lt (by decide)
      simp only [sevenCentralOmegaTarget,sevenCentralOmegaVec,Fin.addCases_right,sevenCentralOmegaRow,
        sevenWindowP,sevenWindowE,show sevenGraphActiveIndex i=k by rfl,ite_eq_right hk,ite_eq_right h40]
      rw [sevenCentralTranslatedRow 18 (k/2) 1 (sevenCentralScaledOddRaw s γ y) (s^3) (c*s^2)
        ((Δ/γ)*s^5) r (sevenCentralOddTarget s (sevenPhysicalSlots y c γ Δ)) hhi hlo hd hf]
      have ha:s^3∈Icc (s0^3) (s1^3):=
        ⟨pow_le_pow_left₀ h0 hs.1 _,pow_le_pow_left₀ hs0 hs.2 _⟩
      have hv:∀ l,k/2≤l→l≤18→|sevenCentralScaledOddRaw s γ y l|≤2*s1^3*b^(20-l):=
        fun l hl hD=>sevenCentralOddRaw_bound s s1 γ y l hs0 hs.2 hD hγ (hO l (hlo.trans hl) hD)
      exact sevenCentralOddWindowAbs 18 (k/2) (sevenCentralScaledOddRaw s γ y) δ h b r 2
        (s^3) (s0^3) (s1^3) ((Δ/γ)*s^5) ((23/100:ℝ)*s1^5) hhi hδ (by dsimp [b];positivity)
        (by norm_num) (pow_nonneg h0 _) ha hξ hv

#print axioms sevenWindowActual_bounds
end
end ChapterSixVolume
end

-- SevenConeShiftedMonotonic.lean
section
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 4000000

theorem sevenConeSumR_nonneg (i D:ℕ):0≤sevenConeSumR i D:=by
  unfold sevenConeSumR
  positivity

def sevenShiftBRSlope (j:ℕ) (d:ℝ):ℝ:=
  if j%2=0 then 0 else (Nat.choose 19 (j/2):ℝ)*(d/22)^(19-j/2)

theorem sevenShiftBR_affine (j:ℕ) (d a b:ℝ):
    sevenShiftBR j d a b=sevenShiftBR j d a 0+b*sevenShiftBRSlope j d:=by
  by_cases h:j%2=0 <;> simp [sevenShiftBR,sevenShiftBRSlope,h]
  ring

theorem sevenShiftBR_base_nonneg (j:ℕ) (d a:ℝ) (hd:0≤d) (ha:0≤a):
    0≤sevenShiftBR j d a 0:=by
  unfold sevenShiftBR
  split
  · have h:=sevenConeSumR_nonneg (j/2) 20
    positivity
  · have h:=sevenConeSumR_nonneg (j/2) 18
    positivity

theorem sevenShiftBR_slope_nonneg (j:ℕ) (d:ℝ) (hd:0≤d):
    0≤sevenShiftBRSlope j d:=by
  unfold sevenShiftBRSlope
  split <;> positivity

/-- Original threshold ratio monotonicity for a nonnegative affine
coefficient bound and a positive power. No sample extrapolation. -/
theorem sevenAffinePower_bound (m:ℕ) (hm:m≠0) (p q c b0 b:ℝ)
    (hp:0≤p) (hq:0≤q) (hb0:0<b0) (hb:b0≤b)
    (h:p+b0*q<(c*b0)^m):
    p+b*q<(c*b)^m:=by
  let t:=b/b0
  have ht:1≤t:=by dsimp [t]; exact (le_div_iff₀ hb0).2 (by simpa using hb)
  have ht0:0<t:=lt_of_lt_of_le zero_lt_one ht
  have htb:t*b0=b:=by dsimp [t];field_simp
  have htp:t≤t^m:=le_self_pow₀ ht hm
  have hbase:0≤p+b0*q:=add_nonneg hp (mul_nonneg hb0.le hq)
  calc
    p+b*q≤t*(p+b0*q):=by
      rw [←htb]
      nlinarith [mul_nonneg (sub_nonneg.mpr ht) hp]
    _≤t^m*(p+b0*q):=mul_le_mul_of_nonneg_right htp hbase
    _<t^m*(c*b0)^m:=mul_lt_mul_of_pos_left h (pow_pos ht0 _)
    _=(c*b)^m:=by rw [←mul_pow,←htb];congr 1;ring

theorem sevenShiftBR_largeOmega (j:ℕ) (m:ℕ) (hm:m≠0) (d a b0 b:ℝ)
    (hd:0≤d) (ha:0≤a) (hb0:0<b0) (hb:b0≤b)
    (h:sevenShiftBR j d a b0<((1123/100:ℝ)*b0)^m):
    sevenShiftBR j d a b<((1123/100:ℝ)*b)^m:=by
  rw [sevenShiftBR_affine] at h ⊢
  exact sevenAffinePower_bound m hm _ _ _ _ _ (sevenShiftBR_base_nonneg j d a hd ha)
    (sevenShiftBR_slope_nonneg j d hd) hb0 hb h

theorem sevenConeRows_index (j:Fin 36):coneRows[j.val]! = sevenGraphActiveIndex j:=by
  fin_cases j <;> decide +kernel

theorem sevenConeWeight_ge_two (j:Fin 36):2≤coneWeight (sevenGraphActiveIndex j):=by
  rcases sevenGraphActiveIndex_cases j with h|h
  · simp only [coneWeight,h.1,ite_true];omega
  · have hn:¬sevenGraphActiveIndex j%2=0:=by omega
    simp only [coneWeight,ite_eq_right hn];omega

theorem sevenShiftBR_centralThreshold (j:Fin 36) (b:ℝ) (hb:(23/100:ℝ)≤b):
    sevenShiftBR (sevenGraphActiveIndex j) (159/100) 2 b<
      ((1123/100:ℝ)*b)^coneWeight (sevenGraphActiveIndex j):=by
  have hr:=actualCentralConstants j
  have hh:=(Rat.cast_lt (K:=ℝ)).2 hr
  push_cast at hh
  rw [sevenShiftBR_cast,sevenConeRows_index] at hh
  norm_num at hh
  apply sevenShiftBR_largeOmega _ _ (by have:=sevenConeWeight_ge_two j;omega)
    (159/100) 2 (23/100) b (by norm_num) (by norm_num) (by norm_num) hb
  simpa only [show (1123/100:ℝ)*(23/100)=25829/10000 by norm_num] using hh

def sevenOuterWeight (j:ℕ) (t K:ℝ):ℝ:=
  t^coneWeight j*sevenShiftBR j 1 (t^2)⁻¹ (K/t)

def sevenOuterEvenBase (i:ℕ):ℝ:=
  sevenConeSumR i 20+((21-i:ℕ):ℝ)*(Nat.choose 22 i:ℝ)/22^(22-i)
def sevenOuterOddHigh (i:ℕ):ℝ:=
  ((19-i:ℕ):ℝ)*(Nat.choose 20 i:ℝ)/22^(20-i)
def sevenOuterOddXi (i:ℕ):ℝ:=
  (Nat.choose 19 i:ℝ)*(1/22:ℝ)^(19-i)

theorem sevenOuterWeight_even (j:ℕ) (t K:ℝ) (h:j%2=0):
    sevenOuterWeight j t K=t^(22-j/2)*sevenOuterEvenBase (j/2):=by
  simp [sevenOuterWeight,sevenShiftBR,coneWeight,h,sevenOuterEvenBase]

theorem sevenOuterWeight_odd (j:ℕ) (t K:ℝ) (h:¬j%2=0)
    (hi:j/2≤18) (ht:t≠0):
    sevenOuterWeight j t K=
      t^(18-j/2)*sevenConeSumR (j/2) 18+
      t^(20-j/2)*sevenOuterOddHigh (j/2)+
      K*t^(19-j/2)*sevenOuterOddXi (j/2):=by
  have h2:20-j/2=18-j/2+2:=by omega
  have h1:20-j/2=19-j/2+1:=by omega
  have hp:t^(20-j/2)*(t^2)⁻¹=t^(18-j/2):=by
    rw [h2,pow_add]
    field_simp
  have hq:t^(20-j/2)*(K/t)=K*t^(19-j/2):=by
    rw [h1,pow_add,pow_one]
    field_simp
  simp only [sevenOuterWeight,sevenShiftBR,coneWeight,ite_eq_right h,one_pow,one_mul,
    sevenOuterOddHigh,sevenOuterOddXi]
  rw [mul_add,mul_add,←mul_assoc,hp]
  calc
    _=t^(18-j/2)*sevenConeSumR (j/2) 18+
      t^(20-j/2)*(((19-j/2:ℕ):ℝ)*(Nat.choose 20 (j/2):ℝ)/22^(20-j/2))+
      (t^(20-j/2)*(K/t))*(Nat.choose 19 (j/2):ℝ)*(1/22:ℝ)^(19-j/2):=by ring
    _=_:=by rw [hq];ring

/-- After clearing t^{-1}, t^{-2}, every actual coefficient is a sum
of nonnegative powers (m−2, m, m−1) of t. -/
theorem sevenOuterWeight_mono (j:Fin 36) (t T K:ℝ) (ht:0<t) (hT:t≤T) (hK:0≤K):
    sevenOuterWeight (sevenGraphActiveIndex j) t K≤sevenOuterWeight (sevenGraphActiveIndex j) T K:=by
  have hT0:0<T:=ht.trans_le hT
  rcases sevenGraphActiveIndex_cases j with h|h
  · rw [sevenOuterWeight_even _ _ _ h.1,sevenOuterWeight_even _ _ _ h.1]
    have hp:0≤sevenOuterEvenBase (sevenGraphActiveIndex j/2):=by
      unfold sevenOuterEvenBase
      have hS:=sevenConeSumR_nonneg (sevenGraphActiveIndex j/2) 20
      positivity
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.le hT _) hp
  · have hn:¬sevenGraphActiveIndex j%2=0:=by omega
    rw [sevenOuterWeight_odd _ _ _ hn h.2.2 ht.ne',sevenOuterWeight_odd _ _ _ hn h.2.2 hT0.ne']
    have hS:=sevenConeSumR_nonneg (sevenGraphActiveIndex j/2) 18
    have hH:0≤sevenOuterOddHigh (sevenGraphActiveIndex j/2):=by unfold sevenOuterOddHigh;positivity
    have hX:0≤sevenOuterOddXi (sevenGraphActiveIndex j/2):=by unfold sevenOuterOddXi;positivity
    exact add_le_add
      (add_le_add (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.le hT _) hS)
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.le hT _) hH))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le hT _) hK) hX)

theorem sevenShiftBR_outerThreshold (j:Fin 36) (t b:ℝ) (ht:0<t)
    (hT:t≤708/1000) (hb:(1/10:ℝ)/t≤b):
    sevenShiftBR (sevenGraphActiveIndex j) 1 (t^2)⁻¹ b<
      ((1123/100:ℝ)*b)^coneWeight (sevenGraphActiveIndex j):=by
  let m:=coneWeight (sevenGraphActiveIndex j)
  have hq:=actualOuterConstants j
  have hh:=(Rat.cast_lt (K:=ℝ)).2 hq
  push_cast at hh
  rw [sevenShiftBR_cast,sevenConeRows_index] at hh
  have hc:sevenOuterWeight (sevenGraphActiveIndex j) (708/1000) (1/10)<((1123/100:ℝ)*(1/10))^m:=by
    norm_num [sevenOuterWeight,m] at hh ⊢
    exact hh
  have hnum:=lt_of_le_of_lt (sevenOuterWeight_mono j t (708/1000) (1/10) ht hT (by norm_num)) hc
  have hbase:sevenShiftBR (sevenGraphActiveIndex j) 1 (t^2)⁻¹ ((1/10)/t)<
      ((1123/100:ℝ)*((1/10)/t))^m:=by
    apply (mul_lt_mul_iff_right₀ (pow_pos ht m)).mp
    change sevenOuterWeight (sevenGraphActiveIndex j) t (1/10)<_
    refine hnum.trans_eq ?_
    rw [←mul_pow]
    congr 1
    field_simp
  exact sevenShiftBR_largeOmega _ m (by have:=sevenConeWeight_ge_two j;omega) 1 (t^2)⁻¹
    ((1/10)/t) b (by norm_num) (by positivity) (by positivity) hb hbase

#print axioms sevenShiftBR_centralThreshold
#print axioms sevenShiftBR_outerThreshold
end
end ChapterSixVolume
end

-- SevenCentralRadiusRectangle.lean
section
open Set
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 3000000

theorem sevenCentralRadiusSq {R:ℝ} (h0:0≤R) (hR:R^3≤2):
    R^2≤(159/100:ℝ):=by
  have h:(R^2)^3≤(2:ℝ)^2:=by
    rw [←pow_mul,show 2*3=3*2 by decide,pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg h0 _) hR _
  by_contra! hn
  have hh:=pow_lt_pow_left₀ hn (by norm_num : 0≤(159/100:ℝ)) (by decide : 3≠0)
  norm_num at hh h
  linarith

theorem sevenCentralRawEven_from_radius (R:ℝ) (y:ℕ→ℝ)
    (h0:0≤R) (hR:R^3≤2)
    (hy:∀ j∈slots,|y j|≤R^(44-j)) (l:ℕ) (hlo:3≤l) (hhi:l≤20):
    |y (2*l)|≤(159/100:ℝ)^(22-l):=by
  have hm:2*l∈slots:=by
    simp [slots]
    omega
  have h:=hy (2*l) hm
  rw [show 44-2*l=2*(22-l) by omega,pow_mul] at h
  exact h.trans (pow_le_pow_left₀ (pow_nonneg h0 _) (sevenCentralRadiusSq h0 hR) _)

theorem sevenCentralRawOdd_from_radius (R:ℝ) (y:ℕ→ℝ)
    (h0:0≤R) (hR:R^3≤2)
    (hy:∀ j∈slots,|y j|≤R^(44-j)) (l:ℕ) (hlo:1≤l) (hhi:l≤18):
    |y (2*l+1)|≤2*(159/100:ℝ)^(20-l):=by
  have hm:2*l+1∈slots:=by
    simp [slots]
    omega
  have h:=hy (2*l+1) hm
  rw [show 44-(2*l+1)=3+2*(20-l) by omega,pow_add,pow_mul] at h
  exact h.trans (mul_le_mul hR
    (pow_le_pow_left₀ (pow_nonneg h0 _) (sevenCentralRadiusSq h0 hR) _)
    (pow_nonneg (pow_nonneg h0 _) _) (by norm_num))

/-- Actual normalized original radius assumptions imply all retained
physical central coefficient bounds and one of the ten original
closed rectangle regions. The same chosen rectangle is valid for the
full scale interval and the two endpoint slices. -/
theorem sevenCentralRadiusRectangle (R:ℝ) (y:ℕ→ℝ) (c γ Δ:ℝ)
    (h0:0≤R) (hR:R^3≤2) (h42:|y 42|≤R^2)
    (hy:∀ j∈slots,|y j|≤R^(44-j))
    (hc:c=y 42/22) (hγ:|γ|=1) (hΩ:|Δ/γ|≤23/100):
    ∃ i:Fin 10, let Q:=rects i
      rectContains Q (y 42) (y 40/(159/100:ℝ)^2) ∧
      ∀ s0 s1 s:ℝ,0≤s0→s∈Icc s0 s1→∀ j:Fin 38,
        |sevenCentralOmegaTarget (sevenWindowR Q) c (Δ/γ) (sevenPhysicalSlots y c γ Δ) s j-
          sevenWindowP Q s0 s1 (sevenWindowR Q) j|≤sevenWindowE Q s0 s1 (sevenWindowR Q) j:=by
  have hD:|y 42|≤(159/100:ℝ):=h42.trans (sevenCentralRadiusSq h0 hR)
  have hP:|y 40/(159/100:ℝ)^2|≤1:=by
    rw [abs_div,abs_of_nonneg (by positivity : 0≤(159/100:ℝ)^2)]
    apply (div_le_iff₀ (by positivity : 0<(159/100:ℝ)^2)).2
    have h:=sevenCentralRawEven_from_radius R y h0 hR hy 20 (by decide) (by decide)
    norm_num at h ⊢
    exact h
  have hD' : y 42 ∈ Icc (-159/100:ℝ) (159/100) := by
    refine ⟨?_,(abs_le.mp hD).2⟩
    linarith [(abs_le.mp hD).1]
  have hP' : y 40/(159/100:ℝ)^2 ∈ Icc (-1:ℝ) 1 := abs_le.mp hP
  obtain ⟨i,hi⟩:=rects_cover (y 42) (y 40/(159/100:ℝ)^2) hD' hP'
  refine ⟨i,hi,?_⟩
  intro s0 s1 s hs0 hs j
  exact sevenWindowActual_bounds (rects i) s s0 s1 (sevenWindowR (rects i))
    y c γ Δ hs0 hs hc hγ hi.1 hi.2 hΩ
    (fun l hlo hhi=>sevenCentralRawEven_from_radius R y h0 hR hy l hlo hhi)
    (fun l hlo hhi=>sevenCentralRawOdd_from_radius R y h0 hR hy l hlo hhi) j

#print axioms sevenCentralRadiusRectangle
end
end ChapterSixVolume
end

-- SevenCentralCheckedBoxPredicates.lean
section
open Set
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 500000
set_option maxRecDepth 12000

def SevenCentralPExact (i:Fin 10) (d:SevenConeBoxData):Prop:=
  d.p=sevenWindowP (rects i) (rects i).slo (rects i).shi (sevenWindowR (rects i))

def SevenCentralEExact (i:Fin 10) (d:SevenConeBoxData):Prop:=
  d.e=sevenWindowE (rects i) (rects i).slo (rects i).shi (sevenWindowR (rects i))

def SevenCentralRowsExact (i:Fin 10) (d:SevenConeBoxData):Prop:=
  ∀ v:SevenConeJoin,(∀ j:Fin 74,|v j|≤1)→∀ j:Fin 36,
    |(d.B0.mulVec (sevenCentralRawRoot d (sevenWindowR (rects i)) (sevenConeNormalizedPoint d v))) j-
      d.r j*leftPart (m:=36) (n:=38) v j|<d.r j

def SevenCentralEndpointLow (i:Fin 10) (d:SevenConeBoxData):Prop:=
  let Q:=rects i
  let d':=sevenCentralEndpointBox d (sevenWindowP Q Q.slo Q.slo (sevenWindowR Q))
    (sevenWindowE Q Q.slo Q.slo (sevenWindowR Q))
  sevenConePointWidth d' 5<d'.x0 5-Q.slo^3

def SevenCentralEndpointHigh (i:Fin 10) (d:SevenConeBoxData):Prop:=
  let Q:=rects i
  let d':=sevenCentralEndpointBox d (sevenWindowP Q Q.shi Q.shi (sevenWindowR Q))
    (sevenWindowE Q Q.shi Q.shi (sevenWindowR Q))
  sevenConePointWidth d' 5<Q.shi^3-d'.x0 5

end
end ChapterSixVolume
end
