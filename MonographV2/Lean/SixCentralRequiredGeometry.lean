import SixSourceExteriorBounds
import SixOriginalBoxDomains
open Polynomial MultiplicationBudget Set
namespace ChapterSixVolume
noncomputable section
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

attribute [local irreducible] sixSourceShiftEven sixSourceShiftOdd sixShiftBound

/-- Actual absolute q-radius in each of the six original signed
intervals. The other central required radii use B_j of this value,
not the looser outer H_j. -/
def sixCentralQBound (i:Fin 6):ℚ:=
  let p:=sixCentralIntervals.getD i.val (0,0)
  max p.1.natAbs p.2.natAbs

theorem sixCentral_q_bound (i:Fin 6) (q:ℝ) (h:sixCentralContains i q):
    |q|≤(sixCentralQBound i:ℝ):=by
  fin_cases i <;> norm_num [sixCentralContains,sixCentralQBound,sixCentralIntervals] at h ⊢ <;>
    exact abs_le.mpr ⟨by linarith [h.1],by linarith [h.2]⟩

/-- All actual central row bounds simultaneously, with the particular
signed interval radius r. Applies to all six boxes after the common
gamma normalization; no per-box algebraic proof is required. -/
theorem sixCentral_shift_rows (u:ℕ→ℝ) (c γ:ℝ) (r:ℚ)
    (hg:γ≠0) (h32:u 32=1) (h31:u 31=0) (h30:u 30=16*c) (h29:u 29=γ)
    (hc:|c|≤17/20) (hΩ:|sixSourceOmega u c γ|≤19/3)
    (hq:|sixSourceQ u c γ|≤(r:ℝ))
    (he:∀ m:ℕ,3≤m→m≤14→|u (2*m)|≤(68/5:ℝ)^(16-m))
    (ho:∀ m:ℕ,1≤m→m≤11→|u (2*m+1)/γ|≤50*(68/5:ℝ)^(14-m)):
    ∀ i:Fin 24,|sixSourceShiftSlots u c γ (sixOuterSlot i)|≤(sixShiftBound (sixOuterSlot i).val r:ℝ):=by
  obtain ⟨_,_,_,_,_,hA25⟩:=six_source_top_slots u c γ h32 h31 h30 h29 hg
  have hc':|c|≤(68/5:ℝ)*1/16:=by norm_num;exact hc
  have hEvenShift : ∀ i:Fin 15, (3:ℕ)≤ i.val →
      |(sixSourceShiftEven u c).coeff i.val|≤(sixShiftBound (2*i.val) r:ℝ):=by
    intro i hi
    have h:=sixSourceEven_scaled_bound u c 1 r i (by norm_num) hc' h32 h30
      (fun m hm hm14=>by simpa using he m (hi.trans hm) hm14)
    simpa using h
  have hOddShift : ∀ i:Fin 12, (1:ℕ)≤ i.val →
      |(sixSourceShiftOdd u c γ).coeff i.val|≤(sixShiftBound (2*i.val+1) r:ℝ):=by
    intro i hi
    have hhq:|sixSourceQ u c γ|≤(r:ℝ)*(1:ℝ)^2:=by simpa using hq
    have hhΩ:|sixSourceOmega u c γ|≤(19/3:ℝ)*1:=by simpa using hΩ
    have h:=sixSourceOdd_scaled_bound u c γ 1 r i (by norm_num) hc' hhq hhΩ h29 h31 hg
      (fun m hm hm11=>by simpa using ho m (hi.trans hm) hm11)
    simpa using h
  intro i
  fin_cases i
  · change |(sixSourceShiftEven u c).coeff 14|≤(sixShiftBound 28 r:ℝ)
    exact hEvenShift (14:Fin 15) (by decide)
  · change |(sixSourceShiftEven u c).coeff 13|≤(sixShiftBound 26 r:ℝ)
    exact hEvenShift (13:Fin 15) (by decide)
  · change |sixSourceShiftSlots u c γ 25|≤(sixShiftBound 25 r:ℝ)
    rw [hA25]
    simpa [sixShiftBound] using hq
  · change |(sixSourceShiftEven u c).coeff 12|≤(sixShiftBound 24 r:ℝ)
    exact hEvenShift (12:Fin 15) (by decide)
  · change |(sixSourceShiftOdd u c γ).coeff 11|≤(sixShiftBound 23 r:ℝ)
    exact hOddShift (11:Fin 12) (by decide)
  · change |(sixSourceShiftEven u c).coeff 11|≤(sixShiftBound 22 r:ℝ)
    exact hEvenShift (11:Fin 15) (by decide)
  · change |(sixSourceShiftOdd u c γ).coeff 10|≤(sixShiftBound 21 r:ℝ)
    exact hOddShift (10:Fin 12) (by decide)
  · change |(sixSourceShiftEven u c).coeff 10|≤(sixShiftBound 20 r:ℝ)
    exact hEvenShift (10:Fin 15) (by decide)
  · change |(sixSourceShiftOdd u c γ).coeff 9|≤(sixShiftBound 19 r:ℝ)
    exact hOddShift (9:Fin 12) (by decide)
  · change |(sixSourceShiftEven u c).coeff 9|≤(sixShiftBound 18 r:ℝ)
    exact hEvenShift (9:Fin 15) (by decide)
  · change |(sixSourceShiftOdd u c γ).coeff 8|≤(sixShiftBound 17 r:ℝ)
    exact hOddShift (8:Fin 12) (by decide)
  · change |(sixSourceShiftEven u c).coeff 8|≤(sixShiftBound 16 r:ℝ)
    exact hEvenShift (8:Fin 15) (by decide)
  · change |(sixSourceShiftOdd u c γ).coeff 7|≤(sixShiftBound 15 r:ℝ)
    exact hOddShift (7:Fin 12) (by decide)
  · change |(sixSourceShiftEven u c).coeff 7|≤(sixShiftBound 14 r:ℝ)
    exact hEvenShift (7:Fin 15) (by decide)
  · change |(sixSourceShiftOdd u c γ).coeff 6|≤(sixShiftBound 13 r:ℝ)
    exact hOddShift (6:Fin 12) (by decide)
  · change |(sixSourceShiftEven u c).coeff 6|≤(sixShiftBound 12 r:ℝ)
    exact hEvenShift (6:Fin 15) (by decide)
  · change |(sixSourceShiftOdd u c γ).coeff 5|≤(sixShiftBound 11 r:ℝ)
    exact hOddShift (5:Fin 12) (by decide)
  · change |(sixSourceShiftEven u c).coeff 5|≤(sixShiftBound 10 r:ℝ)
    exact hEvenShift (5:Fin 15) (by decide)
  · change |(sixSourceShiftOdd u c γ).coeff 4|≤(sixShiftBound 9 r:ℝ)
    exact hOddShift (4:Fin 12) (by decide)
  · change |(sixSourceShiftEven u c).coeff 4|≤(sixShiftBound 8 r:ℝ)
    exact hEvenShift (4:Fin 15) (by decide)
  · change |(sixSourceShiftOdd u c γ).coeff 3|≤(sixShiftBound 7 r:ℝ)
    exact hOddShift (3:Fin 12) (by decide)
  · change |(sixSourceShiftEven u c).coeff 3|≤(sixShiftBound 6 r:ℝ)
    exact hEvenShift (3:Fin 15) (by decide)
  · change |(sixSourceShiftOdd u c γ).coeff 2|≤(sixShiftBound 5 r:ℝ)
    exact hOddShift (2:Fin 12) (by decide)
  · change |(sixSourceShiftOdd u c γ).coeff 1|≤(sixShiftBound 3 r:ℝ)
    exact hOddShift (1:Fin 12) (by decide)

/-- Original qT² interval with arbitrary sign of q, including all four
corners. This is exactly the radius in original B-THREE-32 §3. -/
def sixCentralCornerRadius (l r T0 T1 q0:ℝ):ℝ:=
  max (max |l*T0^2-q0| |l*T1^2-q0|) (max |r*T0^2-q0| |r*T1^2-q0|)

private theorem six_abs_between_bound (l t r M:ℝ) (hl:l≤t) (hr:t≤r)
    (hL:|l|≤M) (hR:|r|≤M):|t|≤M:=
  abs_le.mpr ⟨(neg_le_neg hL).trans ((neg_abs_le _).trans hl),
    hr.trans ((le_abs_self _).trans hR)⟩

theorem sixCentral_q_radius (q l r T T0 T1 q0:ℝ)
    (hql:l≤q) (hqr:q≤r) (hT0:0≤T0) (hTl:T0≤|T|) (hTh:|T|≤T1):
    |q*T^2-q0|≤sixCentralCornerRadius l r T0 T1 q0:=by
  let M:=sixCentralCornerRadius l r T0 T1 q0
  have hlow:T0^2≤T^2:=by
    have h:=pow_le_pow_left₀ hT0 hTl 2
    simpa only [sq_abs] using h
  have hhigh:T^2≤T1^2:=by
    have h:=pow_le_pow_left₀ (abs_nonneg T) hTh 2
    simpa only [sq_abs] using h
  have hend (x:ℝ) (h0:|x*T0^2-q0|≤M) (h1:|x*T1^2-q0|≤M):|x*T^2-q0|≤M:=by
    by_cases hx:0≤x
    · exact six_abs_between_bound _ _ _ _
        (sub_le_sub_right (mul_le_mul_of_nonneg_left hlow hx) _)
        (sub_le_sub_right (mul_le_mul_of_nonneg_left hhigh hx) _) h0 h1
    · exact six_abs_between_bound _ _ _ _
        (sub_le_sub_right (mul_le_mul_of_nonpos_left hhigh (le_of_not_ge hx)) _)
        (sub_le_sub_right (mul_le_mul_of_nonpos_left hlow (le_of_not_ge hx)) _) h1 h0
  have hl:|l*T^2-q0|≤M:=hend l
    ((le_max_left _ _).trans (le_max_left _ _)) ((le_max_right _ _).trans (le_max_left _ _))
  have hr:|r*T^2-q0|≤M:=hend r
    ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _))
  exact six_abs_between_bound _ _ _ _
    (sub_le_sub_right (mul_le_mul_of_nonneg_right hql (sq_nonneg T)) _)
    (sub_le_sub_right (mul_le_mul_of_nonneg_right hqr (sq_nonneg T)) _) hl hr

/-- Required central exterior row at any certified |T|≤T1. H is
nonnegative automatically from its bound on the actual row. -/
theorem sixCentral_required_row (ell H T T1:ℝ) (w:ℕ)
    (hrow:|ell|≤H) (hT:|T|≤T1):|ell*T^w|≤H*T1^w:=by
  rw [abs_mul,abs_pow]
  exact (mul_le_mul_of_nonneg_right hrow (pow_nonneg (abs_nonneg _) _)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hT _) ((abs_nonneg _).trans hrow))

#print axioms sixCentral_q_bound
#print axioms sixCentral_shift_rows
#print axioms sixCentral_q_radius
#print axioms sixCentral_required_row
end
end ChapterSixVolume
