import BRowPivots
open Polynomial
namespace MultiplicationBudget.BRowBridge
open OrderedB
noncomputable section
variable {R : Type} [CommRing R] [Nontrivial R] [Algebra ℚ R]
set_option maxHeartbeats 1000000

def third (v : R) : R := algebraMap ℚ R (1/3) * v
def half (v : R) : R := algebraMap ℚ R (1/2) * v

omit [Nontrivial R] in
lemma three_third (v : R) : 3*third v=v := by
  unfold third
  have h : (3:R)*algebraMap ℚ R (1/3)=1 := by
    rw [←map_ofNat (algebraMap ℚ R) 3,←map_mul]; norm_num
  rw [←mul_assoc,h,one_mul]

omit [Nontrivial R] in
lemma two_half (v : R) : 2*half v=v := by
  unfold half
  have h : (2:R)*algebraMap ℚ R (1/2)=1 := by
    rw [←map_ofNat (algebraMap ℚ R) 2,←map_mul]; norm_num
  rw [←mul_assoc,h,one_mul]

structure RowInput (R : Type) where
  a : R
  b : R
  d : R
  f : R
  g : R
  x : R
  t : R
  u : R
  c : R
  s : R
  r : R

def hOf (Y T : R[X]) : R :=
  (vOf Y T).coeff 3 - (vOf Y T).coeff 6 * (wOf Y T).coeff 1 -
    (vOf Y T).coeff 5 * (wOf Y T).coeff 2 + 2*(wOf Y T).coeff 2*(wOf Y T).coeff 1

def fixL (Y T : R[X]) (k : ℕ) (goal : R) : R[X] :=
  T + C (third (goal - (lOf Y T).coeff k))*X^k

def fixP (Y T : R[X]) (k : ℕ) (goal : R) : R[X] :=
  T + C (half ((pOf Y T).coeff (8+k) - goal))*X^k

omit [Nontrivial R] [Algebra ℚ R] in
lemma monomial_bound (a : R) (k : ℕ) : (C a*X^k).natDegree≤k := by
  exact (natDegree_C_mul_le ..).trans (natDegree_X_pow_le _)

omit [Nontrivial R] [Algebra ℚ R] in
lemma monomial_coeff (a : R) (k : ℕ) : (C a*X^k).coeff k=a := by
  simp [coeff_C_mul,coeff_X_pow]

omit [Nontrivial R] in
lemma fixL_center {Y T : R[X]} (ht : Centered T 12) {k : ℕ} (hk : k≤7) (goal : R) :
    Centered (fixL Y T k goal) 12 :=
  ht.add (by have := monomial_bound (third (goal-(lOf Y T).coeff k)) k;omega)

omit [Nontrivial R] in
lemma fixP_center {Y T : R[X]} (ht : Centered T 12) {k : ℕ} (hk : k<4) (goal : R) :
    Centered (fixP Y T k goal) 12 :=
  ht.add (by have := monomial_bound (half ((pOf Y T).coeff (8+k)-goal)) k;omega)

lemma fixL_exact {Y T : R[X]} (hy : Centered Y 32) (ht : Centered T 12)
    {k : ℕ} (h4 : 4≤k) (hk : k≤7) (goal : R) : (lOf Y (fixL Y T k goal)).coeff k=goal := by
  rw [fixL,l_diff_coeff hy ht (monomial_bound _ _) h4 hk,monomial_coeff,three_third]
  ring

lemma fixP_exact {Y T : R[X]} (hy : Centered Y 32) (ht : Centered T 12)
    {k : ℕ} (hk : k<4) (goal : R) : (pOf Y (fixP Y T k goal)).coeff (8+k)=goal := by
  rw [fixP,p_diff_coeff hy ht (monomial_bound _ _) hk,monomial_coeff,two_half]
  ring

lemma fixL_keep {Y T : R[X]} (hy : Centered Y 32) (ht : Centered T 12)
    {k j : ℕ} (hk : k≤7) (hj : k<j) (goal : R) :
    (lOf Y (fixL Y T k goal)).coeff j = (lOf Y T).coeff j := by
  have h:=l_diff_bound hy ht (monomial_bound (third (goal-(lOf Y T).coeff k)) k) hk
  change (lOf Y (fixL Y T k goal) - lOf Y T).natDegree≤k at h
  have h0:=coeff_eq_zero_of_natDegree_lt (h.trans_lt hj)
  rw [coeff_sub] at h0
  exact sub_eq_zero.mp h0

lemma fixP_keep {Y T : R[X]} (hy : Centered Y 32) (ht : Centered T 12)
    {k j : ℕ} (hk : k<4) (hj : 8+k<j) (goal : R) :
    (pOf Y (fixP Y T k goal)).coeff j = (pOf Y T).coeff j := by
  have h:=p_diff_bound hy ht (monomial_bound (half ((pOf Y T).coeff (8+k)-goal)) k) hk
  change (pOf Y (fixP Y T k goal) - pOf Y T).natDegree≤8+k at h
  have h0:=coeff_eq_zero_of_natDegree_lt (h.trans_lt hj)
  rw [coeff_sub] at h0
  exact sub_eq_zero.mp h0

lemma fixP_v {Y T : R[X]} (hy : Centered Y 32) (ht : Centered T 12)
    {k : ℕ} (hk : k<4) (goal : R) :
    vOf Y (fixP Y T k goal) = vOf Y T := by
  exact v_diff_zero hy ht (monomial_bound _ _) hk

lemma fixP_w {Y T : R[X]} (hy : Centered Y 32) (ht : Centered T 12)
    {k : ℕ} (hk : k<4) (goal : R) :
    wOf Y (fixP Y T k goal) = wOf Y T := by
  exact w_diff_eq hy ht (monomial_bound _ _) (by omega)

lemma fixP_h {Y T : R[X]} (hy : Centered Y 32) (ht : Centered T 12)
    {k : ℕ} (hk : k<4) (goal : R) :
    hOf Y (fixP Y T k goal) = hOf Y T := by
  simp only [hOf,fixP_v hy ht hk,fixP_w hy ht hk]

lemma fixP_Lkeep {Y T : R[X]} (hy : Centered Y 32) (ht : Centered T 12)
    {k j : ℕ} (hk : k<4) (hj : k<j) (goal : R) :
    (lOf Y (fixP Y T k goal)).coeff j = (lOf Y T).coeff j := by
  have h:=l_diff_bound hy ht (monomial_bound (half ((pOf Y T).coeff (8+k)-goal)) k) (by omega)
  change (lOf Y (fixP Y T k goal) - lOf Y T).natDegree≤k at h
  have h0:=coeff_eq_zero_of_natDegree_lt (h.trans_lt hj)
  rw [coeff_sub] at h0
  exact sub_eq_zero.mp h0

def T0 (w : RowInput R) : R[X] :=
  X^12 + C w.a*X^10 + C w.b*X^9 + C w.d*X^8

def T1 (Y : R[X]) (w : RowInput R) := fixL Y (T0 w) 7 0
def T2 (Y : R[X]) (w : RowInput R) := fixL Y (T1 Y w) 6 w.f
def T3 (Y : R[X]) (w : RowInput R) := fixL Y (T2 Y w) 5 w.g
def T4 (Y : R[X]) (w : RowInput R) := fixP Y (T3 Y w) 3 (w.x*hOf Y (T3 Y w))
def T5 (Y : R[X]) (w : RowInput R) := fixP Y (T4 Y w) 2 0
def sectionT (Y : R[X]) (w : RowInput R) := fixP Y (T5 Y w) 1 ((vOf Y (T3 Y w)).coeff 6*w.x*hOf Y (T3 Y w))

omit [Algebra ℚ R] in
lemma T0_center (w : RowInput R) : Centered (T0 w) 12 := by
  have ht : Centered (X^12 : R[X]) 12 := by
    simpa only [←pow_add] using ((centered_X_four (R:=R)).mul centered_X_four).mul centered_X_four
  unfold T0
  exact ((ht.add (by have := monomial_bound w.a 10;omega)).add
    (by have := monomial_bound w.b 9;omega)).add (by have := monomial_bound w.d 8;omega)

lemma T1_center (Y : R[X]) (w : RowInput R) : Centered (T1 Y w) 12 :=
  fixL_center (T0_center w) (by decide) _
lemma T2_center (Y : R[X]) (w : RowInput R) : Centered (T2 Y w) 12 :=
  fixL_center (T1_center Y w) (by decide) _
lemma T3_center (Y : R[X]) (w : RowInput R) : Centered (T3 Y w) 12 :=
  fixL_center (T2_center Y w) (by decide) _
lemma T4_center (Y : R[X]) (w : RowInput R) : Centered (T4 Y w) 12 :=
  fixP_center (T3_center Y w) (by decide) _
lemma T5_center (Y : R[X]) (w : RowInput R) : Centered (T5 Y w) 12 :=
  fixP_center (T4_center Y w) (by decide) _
lemma section_center (Y : R[X]) (w : RowInput R) : Centered (sectionT Y w) 12 :=
  fixP_center (T5_center Y w) (by decide) _

omit [Nontrivial R] in
lemma sectionT_high (Y : R[X]) (w : RowInput R) :
    (sectionT Y w).coeff 10=w.a ∧ (sectionT Y w).coeff 9=w.b ∧ (sectionT Y w).coeff 8=w.d ∧
    (sectionT Y w).coeff 4=0 ∧ (sectionT Y w).coeff 0=0 := by
  simp [sectionT,T5,T4,T3,T2,T1,T0,fixL,fixP,coeff_C_mul,coeff_X_pow]

/-- The original six rational triangular pivots, now exact over every
nontrivial commutative rational algebra, including square-zero algebras. -/
theorem sectionT_rows {Y : R[X]} (hy : Centered Y 32) (w : RowInput R) :
    let T:=sectionT Y w
    (lOf Y T).coeff 7=0 ∧ (lOf Y T).coeff 6=w.f ∧ (lOf Y T).coeff 5=w.g ∧
    (pOf Y T).coeff 11=w.x*hOf Y T ∧ (pOf Y T).coeff 10=0 ∧
    (pOf Y T).coeff 9=(vOf Y T).coeff 6*w.x*hOf Y T := by
  dsimp only
  have h7 : (lOf Y (T1 Y w)).coeff 7=0 := fixL_exact hy (T0_center w) (by decide) (by decide) _
  have h6 : (lOf Y (T2 Y w)).coeff 6=w.f := fixL_exact hy (T1_center Y w) (by decide) (by decide) _
  have h5 : (lOf Y (T3 Y w)).coeff 5=w.g := fixL_exact hy (T2_center Y w) (by decide) (by decide) _
  have h11 : (pOf Y (T4 Y w)).coeff 11=w.x*hOf Y (T3 Y w) :=
    fixP_exact hy (T3_center Y w) (by decide) _
  have h10 : (pOf Y (T5 Y w)).coeff 10=0 := fixP_exact hy (T4_center Y w) (by decide) _
  have h9 : (pOf Y (sectionT Y w)).coeff 9=(vOf Y (T3 Y w)).coeff 6*w.x*hOf Y (T3 Y w) :=
    fixP_exact hy (T5_center Y w) (by decide) _
  have hv4 : vOf Y (T4 Y w)=vOf Y (T3 Y w) := fixP_v hy (T3_center Y w) (by decide) _
  have hv5 : vOf Y (T5 Y w)=vOf Y (T4 Y w) := fixP_v hy (T4_center Y w) (by decide) _
  have hv6 : vOf Y (sectionT Y w)=vOf Y (T5 Y w) := fixP_v hy (T5_center Y w) (by decide) _
  have hh4 : hOf Y (T4 Y w)=hOf Y (T3 Y w) := fixP_h hy (T3_center Y w) (by decide) _
  have hh5 : hOf Y (T5 Y w)=hOf Y (T4 Y w) := fixP_h hy (T4_center Y w) (by decide) _
  have hh6 : hOf Y (sectionT Y w)=hOf Y (T5 Y w) := fixP_h hy (T5_center Y w) (by decide) _
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · calc
      _ = (lOf Y (T5 Y w)).coeff 7 := fixP_Lkeep hy (T5_center Y w) (by decide) (by decide) _
      _ = (lOf Y (T4 Y w)).coeff 7 := fixP_Lkeep hy (T4_center Y w) (by decide) (by decide) _
      _ = (lOf Y (T3 Y w)).coeff 7 := fixP_Lkeep hy (T3_center Y w) (by decide) (by decide) _
      _ = (lOf Y (T2 Y w)).coeff 7 := fixL_keep hy (T2_center Y w) (by decide) (by decide) _
      _ = (lOf Y (T1 Y w)).coeff 7 := fixL_keep hy (T1_center Y w) (by decide) (by decide) _
      _ = 0 := h7
  · calc
      _ = (lOf Y (T5 Y w)).coeff 6 := fixP_Lkeep hy (T5_center Y w) (by decide) (by decide) _
      _ = (lOf Y (T4 Y w)).coeff 6 := fixP_Lkeep hy (T4_center Y w) (by decide) (by decide) _
      _ = (lOf Y (T3 Y w)).coeff 6 := fixP_Lkeep hy (T3_center Y w) (by decide) (by decide) _
      _ = (lOf Y (T2 Y w)).coeff 6 := fixL_keep hy (T2_center Y w) (by decide) (by decide) _
      _ = _ := h6
  · calc
      _ = (lOf Y (T5 Y w)).coeff 5 := fixP_Lkeep hy (T5_center Y w) (by decide) (by decide) _
      _ = (lOf Y (T4 Y w)).coeff 5 := fixP_Lkeep hy (T4_center Y w) (by decide) (by decide) _
      _ = (lOf Y (T3 Y w)).coeff 5 := fixP_Lkeep hy (T3_center Y w) (by decide) (by decide) _
      _ = _ := h5
  · rw [hh6,hh5,hh4]
    calc
      _ = (pOf Y (T5 Y w)).coeff 11 := fixP_keep hy (T5_center Y w) (by decide) (by decide) _
      _ = (pOf Y (T4 Y w)).coeff 11 := fixP_keep hy (T4_center Y w) (by decide) (by decide) _
      _ = _ := h11
  · exact (fixP_keep hy (T5_center Y w) (by decide) (by decide) _).trans h10
  · rw [hv6,hv5,hv4,hh6,hh5,hh4]
    exact h9

#print axioms sectionT_rows
end
end MultiplicationBudget.BRowBridge
