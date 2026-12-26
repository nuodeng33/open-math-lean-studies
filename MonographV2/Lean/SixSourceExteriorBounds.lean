import SixSourceOuterRaw
import SixConeConstants
open Polynomial MultiplicationBudget Set
namespace ChapterSixVolume
noncomputable section
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

attribute [local irreducible] sixSourceShiftEven sixSourceShiftOdd sixShiftBound

/-- The actual common outer graph's 24 shifted polynomial rows in the
original decreasing-slot order. -/
def sixOuterSlot (i:Fin 24):Fin 33:=sixTauExternalSlot (Fin.succ i)
theorem sixOuterSlot_list (i:Fin 24):
    (sixOuterSlot i).val=sixShiftRows[i.val]!:=by
  fin_cases i <;> decide +kernel

/-- Actual shifted row bounds H_j z^weight at the original maximum,
shared between both outer tests. -/
theorem sixSourceExterior_H (x:Fin 31→ℝ) (hg:sixCenteredInput x 29≠0):
    let u:=sixCenteredInput x
    let c:=u 30/16
    let γ:=u 29
    let z:=sixSourceMax x
    let a:=sixSourceShiftSlots u c γ
    ∀ i:Fin 24,|a (sixOuterSlot i)|≤
      (sixShiftBound (sixOuterSlot i).val (57^2):ℝ)*z^sixShiftWeight (sixOuterSlot i).val:=by
  dsimp only
  let u:=sixCenteredInput x
  let c:=u 30/16
  let γ:=u 29
  let z:=sixSourceMax x
  let a:=sixSourceShiftSlots u c γ
  obtain ⟨hz,hR,hΩ,hq,_⟩:=sixSourceMax_bounds x hg
  obtain ⟨hc,he,ho⟩:=sixSourceRawAtRadius x z hz.le hg hR
  have h32:u 32=1:=by norm_num [u,sixCenteredInput]
  have h31:u 31=0:=by norm_num [u,sixCenteredInput]
  have h30:u 30=16*c:=by dsimp [c];ring
  obtain ⟨_,_,_,_,_,hA25⟩:=six_source_top_slots u c γ h32 h31 h30 rfl hg
  have hEvenShift : ∀ i:Fin 15, (3:ℕ)≤ i.val →
      |(sixSourceShiftEven u c).coeff i.val|≤(sixShiftBound (2*i.val) (57^2):ℝ)*z^(16-i.val):=by
    intro i hi
    exact sixSourceEven_scaled_bound u c z (57^2) i hz.le hc h32 h30
      (fun m hm hm14=>he m (hi.trans hm) hm14)
  have hOddShift : ∀ i:Fin 12, (1:ℕ)≤ i.val →
      |(sixSourceShiftOdd u c γ).coeff i.val|≤(sixShiftBound (2*i.val+1) (57^2):ℝ)*z^(14-i.val):=by
    intro i hi
    have hq':|sixSourceQ u c γ|≤((57^2:ℚ):ℝ)*z^2:=by
      norm_num
      exact hq
    exact sixSourceOdd_scaled_bound u c γ z (57^2) i hz.le hc hq' hΩ rfl h31 hg
      (fun m hm hm11=>ho m (hi.trans hm) hm11)
  intro i
  fin_cases i
  · change |(sixSourceShiftEven u c).coeff 14|≤(sixShiftBound 28 (57^2):ℝ)*z^2
    exact hEvenShift (14:Fin 15) (by decide)
  · change |(sixSourceShiftEven u c).coeff 13|≤(sixShiftBound 26 (57^2):ℝ)*z^3
    exact hEvenShift (13:Fin 15) (by decide)
  · change |sixSourceShiftSlots u c γ 25|≤(sixShiftBound 25 (57^2):ℝ)*z^2
    rw [hA25]
    norm_num [sixShiftBound]
    exact hq
  · change |(sixSourceShiftEven u c).coeff 12|≤(sixShiftBound 24 (57^2):ℝ)*z^4
    exact hEvenShift (12:Fin 15) (by decide)
  · change |(sixSourceShiftOdd u c γ).coeff 11|≤(sixShiftBound 23 (57^2):ℝ)*z^3
    exact hOddShift (11:Fin 12) (by decide)
  · change |(sixSourceShiftEven u c).coeff 11|≤(sixShiftBound 22 (57^2):ℝ)*z^5
    exact hEvenShift (11:Fin 15) (by decide)
  · change |(sixSourceShiftOdd u c γ).coeff 10|≤(sixShiftBound 21 (57^2):ℝ)*z^4
    exact hOddShift (10:Fin 12) (by decide)
  · change |(sixSourceShiftEven u c).coeff 10|≤(sixShiftBound 20 (57^2):ℝ)*z^6
    exact hEvenShift (10:Fin 15) (by decide)
  · change |(sixSourceShiftOdd u c γ).coeff 9|≤(sixShiftBound 19 (57^2):ℝ)*z^5
    exact hOddShift (9:Fin 12) (by decide)
  · change |(sixSourceShiftEven u c).coeff 9|≤(sixShiftBound 18 (57^2):ℝ)*z^7
    exact hEvenShift (9:Fin 15) (by decide)
  · change |(sixSourceShiftOdd u c γ).coeff 8|≤(sixShiftBound 17 (57^2):ℝ)*z^6
    exact hOddShift (8:Fin 12) (by decide)
  · change |(sixSourceShiftEven u c).coeff 8|≤(sixShiftBound 16 (57^2):ℝ)*z^8
    exact hEvenShift (8:Fin 15) (by decide)
  · change |(sixSourceShiftOdd u c γ).coeff 7|≤(sixShiftBound 15 (57^2):ℝ)*z^7
    exact hOddShift (7:Fin 12) (by decide)
  · change |(sixSourceShiftEven u c).coeff 7|≤(sixShiftBound 14 (57^2):ℝ)*z^9
    exact hEvenShift (7:Fin 15) (by decide)
  · change |(sixSourceShiftOdd u c γ).coeff 6|≤(sixShiftBound 13 (57^2):ℝ)*z^8
    exact hOddShift (6:Fin 12) (by decide)
  · change |(sixSourceShiftEven u c).coeff 6|≤(sixShiftBound 12 (57^2):ℝ)*z^10
    exact hEvenShift (6:Fin 15) (by decide)
  · change |(sixSourceShiftOdd u c γ).coeff 5|≤(sixShiftBound 11 (57^2):ℝ)*z^9
    exact hOddShift (5:Fin 12) (by decide)
  · change |(sixSourceShiftEven u c).coeff 5|≤(sixShiftBound 10 (57^2):ℝ)*z^11
    exact hEvenShift (5:Fin 15) (by decide)
  · change |(sixSourceShiftOdd u c γ).coeff 4|≤(sixShiftBound 9 (57^2):ℝ)*z^10
    exact hOddShift (4:Fin 12) (by decide)
  · change |(sixSourceShiftEven u c).coeff 4|≤(sixShiftBound 8 (57^2):ℝ)*z^12
    exact hEvenShift (4:Fin 15) (by decide)
  · change |(sixSourceShiftOdd u c γ).coeff 3|≤(sixShiftBound 7 (57^2):ℝ)*z^11
    exact hOddShift (3:Fin 12) (by decide)
  · change |(sixSourceShiftEven u c).coeff 3|≤(sixShiftBound 6 (57^2):ℝ)*z^13
    exact hEvenShift (3:Fin 15) (by decide)
  · change |(sixSourceShiftOdd u c γ).coeff 2|≤(sixShiftBound 5 (57^2):ℝ)*z^12
    exact hOddShift (2:Fin 12) (by decide)
  · change |(sixSourceShiftOdd u c γ).coeff 1|≤(sixShiftBound 3 (57^2):ℝ)*z^13
    exact hOddShift (1:Fin 12) (by decide)

/-- The original M cone bound, expressed rowwise (equivalent to the
weighted root maximum), including both physical appended entries. -/
theorem sixSourceExterior_C (x:Fin 31→ℝ) (hg:sixCenteredInput x 29≠0):
    let u:=sixCenteredInput x
    let c:=u 30/16
    let γ:=u 29
    let z:=sixSourceMax x
    let a:=sixSourceShiftSlots u c γ
    (∀ i:Fin 24,|a (sixOuterSlot i)|≤(57*z)^sixShiftWeight (sixOuterSlot i).val) ∧
    |γ^2|≤(57*z)^3 ∧ |-c*γ^2|≤(57*z)^4 :=by
  dsimp only
  let u:=sixCenteredInput x
  let c:=u 30/16
  let γ:=u 29
  let z:=sixSourceMax x
  let a:=sixSourceShiftSlots u c γ
  obtain ⟨hz,hR,_,_,hγ⟩:=sixSourceMax_bounds x hg
  obtain ⟨hc,_,_⟩:=sixSourceRawAtRadius x z hz.le hg hR
  have hH:=sixSourceExterior_H x hg
  refine ⟨?_,?_,?_⟩
  · intro i
    have hB:=sixShiftBounds_all i
    rw [←sixOuterSlot_list i] at hB
    have hB':(sixShiftBound (sixOuterSlot i).val (57^2):ℝ)≤
        (57:ℝ)^sixShiftWeight (sixOuterSlot i).val:=by exact_mod_cast hB
    calc
      _≤(sixShiftBound (sixOuterSlot i).val (57^2):ℝ)*z^sixShiftWeight (sixOuterSlot i).val:=hH i
      _≤(57:ℝ)^sixShiftWeight (sixOuterSlot i).val*z^sixShiftWeight (sixOuterSlot i).val:=
        mul_le_mul_of_nonneg_right hB' (pow_nonneg hz.le _)
      _=_:=(mul_pow _ _ _).symm
  · rw [abs_of_nonneg (sq_nonneg γ)]
    exact hγ.trans (pow_le_pow_left₀ hz.le (by linarith) _)
  · rw [abs_mul,abs_neg,abs_of_nonneg (sq_nonneg γ)]
    calc
      _≤((68/5:ℝ)*z/16)*z^3:=mul_le_mul hc hγ (sq_nonneg _) (by positivity)
      _=((68/5:ℝ)/16)*z^4:=by ring
      _≤(57:ℝ)^4*z^4:=mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg hz.le _)
      _=_:=(mul_pow _ _ _).symm

/-- Original special P14 bound used for the ten q-dominant rectangles. -/
theorem sixSourceExterior_P14 (x:Fin 31→ℝ) (hg:sixCenteredInput x 29≠0):
    let u:=sixCenteredInput x
    let c:=u 30/16
    let γ:=u 29
    let z:=sixSourceMax x
    let a:=sixSourceShiftSlots u c γ
    |a 28|≤(21/250:ℝ)*(57*z)^2 :=by
  dsimp only
  have h:=sixSourceExterior_H x hg (0:Fin 24)
  change |sixSourceShiftSlots (sixCenteredInput x) (sixCenteredInput x 30/16)
    (sixCenteredInput x 29) 28|≤(sixShiftBound 28 (57^2):ℝ)*(sixSourceMax x)^2 at h
  have hb:(sixShiftBound 28 (57^2):ℝ)≤(21/250:ℝ)*57^2:=by
    have hq' := (Rat.cast_le (K:=ℝ)).2 sixShiftBounds_28
    push_cast at hq'
    exact hq'
  obtain ⟨hz,_,_,_,_⟩:=sixSourceMax_bounds x hg
  calc
    _≤(sixShiftBound 28 (57^2):ℝ)*(sixSourceMax x)^2:=h
    _≤((21/250:ℝ)*57^2)*(sixSourceMax x)^2:=mul_le_mul_of_nonneg_right hb (sq_nonneg _)
    _=_:=by ring

/-- Exact appended H bounds of the original q rectangle external
radii: H_tau=1, H_kappa=D/16 (not the weaker C powers). -/
theorem sixSourceExterior_appended (x:Fin 31→ℝ) (hg:sixCenteredInput x 29≠0):
    let u:=sixCenteredInput x
    let c:=u 30/16
    let γ:=u 29
    let z:=sixSourceMax x
    |γ^2|≤z^3 ∧ |-c*γ^2|≤((68/5:ℝ)/16)*z^4:=by
  dsimp only
  let u:=sixCenteredInput x
  let c:=u 30/16
  let γ:=u 29
  let z:=sixSourceMax x
  obtain ⟨hz,hR,_,_,hγ⟩:=sixSourceMax_bounds x hg
  obtain ⟨hc,_,_⟩:=sixSourceRawAtRadius x z hz.le hg hR
  constructor
  · rw [abs_of_nonneg (sq_nonneg γ)]
    exact hγ
  · rw [abs_mul,abs_neg,abs_of_nonneg (sq_nonneg γ)]
    calc
      _≤((68/5:ℝ)*z/16)*z^3:=mul_le_mul hc hγ (sq_nonneg _) (by positivity)
      _=((68/5:ℝ)/16)*z^4:=by ring

#print axioms sixSourceExterior_appended
#print axioms sixSourceExterior_H
#print axioms sixSourceExterior_C
#print axioms sixSourceExterior_P14
end
end ChapterSixVolume
