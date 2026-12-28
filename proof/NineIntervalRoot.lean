module

public import NineIntervalBounds

/- The dyadic estimates of MatrixCertificates.IntervalRoot specialized to 512 fractional bits. -/
@[expose] public section

namespace MultiplicationBudget.Nine.Dyadic

open scoped NNReal

/-- One interval certificate covers every target in the specified neighborhood.
Inputs to F are offsets from the center of the parameter box. -/
theorem roots_in_box {n : ℕ} (F : V n → V n) (base : V n)
    (vals C : Fin n → I) (r J : RI n) (R : RM n)
    (rad eta disp : ℝ) (K : ℝ≥0) (hrad : 0 ≤ rad) (heta : 0 ≤ eta)
    (hdisp : 0 ≤ disp) (hK : K < 1) (hroom : disp+(K:ℝ)*rad ≤ rad)
    (hr : ∀ i j, (r i j).Mem (R i j))
    (hf : ∀ i, Covers {x : V n | ‖x‖ ≤ rad}
      (⟨vals i,J i⟩ : Jet n) (fun x=> F x i))
    (hc : ∀ i, (C i).Mem (F 0 i-base i))
    (hlip : ∀ i, (rowBound (errI r J i):ℝ)/(scale:ℝ) ≤ K)
    (hcenter : ∀ i, ((dotI (r i) C).bound:ℝ)/(scale:ℝ) +
      ((rowBound (r i):ℝ)/(scale:ℝ))*eta ≤ disp) :
    ∀ y : V n, (∀ i, |base i-y i| ≤ eta) →
      ∃ x : V n, ‖x‖ ≤ rad ∧ F x = y := by
  intro y hy
  have h0 : (0:V n) ∈ {x : V n | ‖x‖≤rad} := by simpa using hrad
  choose S hs _ using fun i => (hf i).secant 0 h0 0 h0
  have inj : Function.Injective (lin R) :=
    injective_of_error (S:=show RM n from S) hr hs (show (K:ℝ)<1 from hK) K.coe_nonneg hlip
  apply Degree30Tools.exists_root_of_bounds F y (lin R) inj hrad K hK hroom
  · apply (pi_norm_le_iff_of_nonneg hdisp).2
    intro i
    rw [Real.norm_eq_abs]
    exact (center_bound hr (F 0) base y hc hy heta i).trans (hcenter i)
  · intro x z hx hz i
    exact (change_bound hr hf x z y hx hz i).trans
      (mul_le_mul_of_nonneg_right (hlip i) dist_nonneg)

/-- Integer-scaled specialization, convenient for machine-generated rows.
eb is a residual integer bound, rb a row norm bound, and lb the contraction
bound, all in units of 1/2^512. Cross multiplication avoids any floating point. -/
theorem roots_of_raw {n : ℕ} (F : V n → V n) (base : V n)
    (vals C : Fin n → I) (r J : RI n) (R : RM n)
    (rad eta eb rb lb : ℤ) (hrad : 0 ≤ rad) (heta : 0 ≤ eta) (he : 0 ≤ eb)
    (hrb : 0 ≤ rb) (hl : 0 ≤ lb) (hL : lb < scale)
    (room : eb*scale+rb*eta+lb*rad ≤ rad*scale)
    (hr : ∀ i j, (r i j).Mem (R i j))
    (hf : ∀ i, Covers {x : V n | ‖x‖ ≤ (rad:ℝ)/(scale:ℝ)}
      (⟨vals i,J i⟩ : Jet n) (fun x=> F x i))
    (hc : ∀ i, (C i).Mem (F 0 i-base i))
    (boundJ : ∀ i, rowBound (errI r J i) ≤ lb)
    (boundC : ∀ i, (dotI (r i) C).bound ≤ eb)
    (boundR : ∀ i, rowBound (r i) ≤ rb) :
    ∀ y : V n, (∀ i, |base i-y i| ≤ (eta:ℝ)/(scale:ℝ)) →
      ∃ x : V n, ‖x‖ ≤ (rad:ℝ)/(scale:ℝ) ∧ F x = y := by
  have hd := I.scale_pos
  have ln : 0 ≤ (lb:ℝ)/(scale:ℝ) := div_nonneg (by exact_mod_cast hl) hd.le
  let K : ℝ≥0 := ⟨(lb:ℝ)/(scale:ℝ),ln⟩
  have hk : K < 1 := by
    change (lb:ℝ)/(scale:ℝ)<1
    exact (div_lt_one hd).2 (by exact_mod_cast hL)
  have rr : 0 ≤ (rad:ℝ)/(scale:ℝ) := div_nonneg (by exact_mod_cast hrad) hd.le
  have ee : 0 ≤ (eta:ℝ)/(scale:ℝ) := div_nonneg (by exact_mod_cast heta) hd.le
  let a : ℝ := (eb:ℝ)/(scale:ℝ) + ((rb:ℝ)/(scale:ℝ))*((eta:ℝ)/(scale:ℝ))
  have ha : 0 ≤ a := add_nonneg (div_nonneg (by exact_mod_cast he) hd.le)
    (mul_nonneg (div_nonneg (by exact_mod_cast hrb) hd.le) ee)
  have hs : a+(K:ℝ)*((rad:ℝ)/(scale:ℝ)) ≤ (rad:ℝ)/(scale:ℝ) := by
    change (eb:ℝ)/(scale:ℝ) + ((rb:ℝ)/(scale:ℝ))*((eta:ℝ)/(scale:ℝ)) +
      ((lb:ℝ)/(scale:ℝ))*((rad:ℝ)/(scale:ℝ)) ≤ (rad:ℝ)/(scale:ℝ)
    have e : (eb:ℝ)*scale + rb*eta + lb*rad ≤ rad*(scale:ℝ) := by exact_mod_cast room
    field_simp [hd]; linarith only [e]
  refine roots_in_box F base vals C r J R _ _ a K rr ee ha hk hs hr hf hc ?_ ?_
  · intro i
    exact div_le_div_of_nonneg_right (by exact_mod_cast boundJ i) hd.le
  · intro i
    exact add_le_add (div_le_div_of_nonneg_right (by exact_mod_cast boundC i) hd.le)
      (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (by exact_mod_cast boundR i) hd.le) ee)

end MultiplicationBudget.Nine.Dyadic
