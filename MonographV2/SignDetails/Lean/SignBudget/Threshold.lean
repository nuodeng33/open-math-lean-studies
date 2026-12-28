module

public import SignBudget.Model

@[expose] public section
set_option autoImplicit false
open Set Polynomial Finset
open scoped Polynomial Classical
noncomputable section
namespace SignBudget.Pencil

/-!
# A finite dyadic selector for a positive algebraic threshold

The list uses only coefficient pairs, absolute values, arithmetic and real powers.
The proof uses the two largest terms at the root. The list does not use the root.
-/

/-- The upper scale corresponding to a pair of nonzero coefficients. -/
def pairScale (L : ℕ) (p : Poly) (i j : ℕ) : ℝ :=
  ((L : ℝ) * |p.coeff i| / |p.coeff j|) ^ ((↑(j-i) : ℝ)⁻¹)

/-- Dyadic refinements of every coefficient-pair scale for the polynomial list. -/
def thresholds (L : ℕ) (f : ℕ → Poly) : Finset ℝ :=
  (range (L+1)).biUnion fun k =>
    (range (L+1)).biUnion fun i =>
      ((range (L+1)).filter fun j =>
          i < j ∧ (f k).coeff i ≠ 0 ∧ (f k).coeff j ≠ 0).biUnion fun j =>
        (range (2*L+1)).image fun h => pairScale L (f k) i j / 2^h

def accepted (L : ℕ) (f : ℕ → Poly) (accept : ℝ → Bool) : Finset ℝ :=
  (thresholds L f).filter (fun y => 0 < y ∧ accept y = true)

/-- Least accepted positive threshold, or zero if the filtered list is empty. -/
def selected (L : ℕ) (f : ℕ → Poly) (accept : ℝ → Bool) : ℝ :=
  if h : (accepted L f accept).Nonempty then (accepted L f accept).min' h else 0

variable {L i j : ℕ} {p : Poly} {u : ℝ}

private theorem two_terms (hL : 0 < L) (hu : 0 < u)
    (hp : p ≠ 0) (hd : p.natDegree ≤ L) (hroot : p.eval u = 0) :
    ∃ i j : ℕ, i < j ∧ j ≤ L ∧ p.coeff i ≠ 0 ∧ p.coeff j ≠ 0 ∧
      |p.coeff i| * u^i ≤ L * (|p.coeff j| * u^j) ∧
      |p.coeff j| * u^j ≤ L * (|p.coeff i| * u^i) := by
  let S := range (p.natDegree+1)
  let c := fun i : ℕ => p.coeff i * u^i
  let v := fun i : ℕ => |c i|
  have htop : p.natDegree ∈ S := mem_range_succ_iff.mpr le_rfl
  obtain ⟨i, hi, himax⟩ := S.exists_max_image v ⟨_,htop⟩
  have hpos : 0 < v i := by
    apply lt_of_lt_of_le _ (himax _ htop)
    exact abs_pos.mpr (mul_ne_zero
      (by rw [coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hp) (pow_ne_zero _ hu.ne'))
  have hsum : ∑ k ∈ S.erase i, c k = -c i := by
    apply add_eq_zero_iff_eq_neg.mp
    rw [sum_erase_add S c hi]
    simpa only [eval_eq_sum_range] using hroot
  have hne : (S.erase i).Nonempty := by
    apply Finset.ne_empty_iff_nonempty.mp
    intro h
    rw [h, sum_empty] at hsum
    have : c i ≠ 0 := abs_pos.mp hpos
    exact this (by linarith)
  obtain ⟨j,hj,hjmax⟩ := (S.erase i).exists_max_image v hne
  have hji : j ≠ i := ne_of_mem_erase hj
  have hcard : (S.erase i).card ≤ L := by
    rw [card_erase_of_mem hi]
    simpa [S] using hd
  have hratio : v i ≤ L * v j := calc
    v i = |∑ k ∈ S.erase i, c k| := by rw [hsum, abs_neg]
    _ ≤ ∑ k ∈ S.erase i, v k := abs_sum_le_sum_abs c _
    _ ≤ (S.erase i).card • v j := sum_le_card_nsmul _ _ _ hjmax
    _ ≤ L * v j := by
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (abs_nonneg _)
  have hjS := mem_of_mem_erase hj
  have hjpos : 0 < v j := by
    exact (mul_pos_iff_of_pos_left (by positivity : 0 < (L : ℝ))).mp (hpos.trans_le hratio)
  have hrev : v j ≤ L * v i := (himax j hjS).trans
      (le_mul_of_one_le_left hpos.le (by exact_mod_cast hL))
  have hci : p.coeff i ≠ 0 := left_ne_zero_of_mul (abs_pos.mp hpos)
  have hcj : p.coeff j ≠ 0 := left_ne_zero_of_mul (abs_pos.mp hjpos)
  simp only [v, c, abs_mul, abs_of_pos (pow_pos hu _)] at hratio hrev
  rcases lt_or_gt_of_ne hji with h | h
  · exact ⟨j,i,h,(mem_range_succ_iff.mp hi).trans hd,hcj,hci,hrev,hratio⟩
  · exact ⟨i,j,h,(mem_range_succ_iff.mp hjS).trans hd,hci,hcj,hratio,hrev⟩

private theorem scale_bounds (hL : 0 < L) (hu : 0 < u)
    (hij : i < j) (hj : p.coeff j ≠ 0)
    (h1 : |p.coeff i| * u^i ≤ L * (|p.coeff j| * u^j))
    (h2 : |p.coeff j| * u^j ≤ L * (|p.coeff i| * u^i)) :
    u ≤ pairScale L p i j ∧ pairScale L p i j ≤ (L:ℝ)^2 * u := by
  have hd : 0 < j-i := Nat.sub_pos_of_lt hij
  have hb : 0 < |p.coeff j| := abs_pos.mpr hj
  have hpow : u^j = u^(j-i)*u^i := by rw [← pow_add,Nat.sub_add_cancel hij.le]
  rw [hpow] at h1 h2
  have ha : 0 < u^i := pow_pos hu _
  have blo : u^(j-i) ≤ L * |p.coeff i| / |p.coeff j| := by
    apply (le_div_iff₀ hb).mpr
    apply le_of_mul_le_mul_right _ ha
    linarith
  have bhi : L * |p.coeff i| / |p.coeff j| ≤ ((L:ℝ)^2 * u)^(j-i) := by
    apply (div_le_iff₀ hb).mpr
    rw [mul_pow]
    have hL1 : 1 ≤ (L:ℝ)^2 := one_le_pow₀ (by exact_mod_cast hL)
    have hL2 : (L:ℝ)^2 ≤ ((L:ℝ)^2)^(j-i) := by
      simpa using pow_le_pow_right₀ hL1 (show 1 ≤ j-i from hd)
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hL2 (pow_pos hu _).le) hb.le)
    apply le_of_mul_le_mul_right _ ha
    have := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) L)
    linarith
  have hnn : 0 ≤ pairScale L p i j := Real.rpow_nonneg (by positivity) _
  have hid : (pairScale L p i j)^(j-i) = L * |p.coeff i| / |p.coeff j| :=
    Real.rpow_inv_natCast_pow (by positivity) hd.ne'
  exact ⟨le_of_pow_le_pow_left₀ hd.ne' hnn (hid.symm ▸ blo),
         le_of_pow_le_pow_left₀ hd.ne' (by positivity) (hid.symm ▸ bhi)⟩

private theorem dyadic {T : ℝ} (hu : 0 < u) (hlo : u ≤ T)
    (n : ℕ) (hhi : T ≤ 2^n*u) :
    ∃ h : ℕ, h ≤ n ∧ u ≤ T/2^h ∧ T/2^h ≤ 2*u := by
  induction n generalizing T with
  | zero =>
    rw [pow_zero, one_mul] at hhi
    exact ⟨0, le_rfl, by simpa using hlo, by rw [pow_zero, div_one]; linarith⟩
  | succ n ih =>
    rcases le_or_gt T (2*u) with h | h
    · exact ⟨0, Nat.zero_le _, by simpa using hlo, by simpa using h⟩
    rw [pow_succ] at hhi
    obtain ⟨k,hk,hk1,hk2⟩ := ih (T := T/2) (by linarith) (by linarith)
    refine ⟨k+1, Nat.succ_le_succ hk, ?_⟩
    rw [pow_succ, mul_comm, ← div_div]
    exact ⟨hk1,hk2⟩

private theorem nearby {f : ℕ → Poly}
    (hL : 0 < L) (hu : 0 < u)
    (hroot : ∃ k ≤ L, f k ≠ 0 ∧ (f k).natDegree ≤ L ∧ (f k).eval u = 0) :
    ∃ w ∈ thresholds L f, u ≤ w ∧ w ≤ 2*u := by
  obtain ⟨k,hk,hp,hd,hr⟩ := hroot
  obtain ⟨i,j,hij,hj,hci,hcj,h1,h2⟩ := two_terms hL hu hp hd hr
  obtain ⟨hlo,hhi⟩ := scale_bounds hL hu hij hcj h1 h2
  have hh : (L:ℝ)^2 ≤ 2^(2*L) := by
    rw [mul_comm 2 L, pow_mul]
    exact pow_le_pow_left₀ (Nat.cast_nonneg L) (by exact_mod_cast Nat.lt_two_pow_self.le) _
  obtain ⟨h,hh',hlo',hhi'⟩ := dyadic hu hlo (2*L)
    (hhi.trans (mul_le_mul_of_nonneg_right hh hu.le))
  let w := pairScale L (f k) i j / 2^h
  have hw : w ∈ thresholds L f := by
    apply mem_biUnion.mpr
    refine ⟨k,mem_range_succ_iff.mpr hk,mem_biUnion.mpr ?_⟩
    refine ⟨i,mem_range_succ_iff.mpr (hij.le.trans hj),mem_biUnion.mpr ?_⟩
    exact ⟨j,mem_filter.mpr ⟨mem_range_succ_iff.mpr hj, hij, hci, hcj⟩,
      mem_image.mpr ⟨h,mem_range_succ_iff.mpr hh',rfl⟩⟩
  exact ⟨w,hw,hlo',hhi'⟩

/-- If a positive threshold is a zero of one of the given nonzero polynomials
and the Boolean predicate recognizes its upper ray, the selected value
overestimates that threshold by a factor of at most two. -/
theorem select_bounds {f : ℕ → Poly} {accept : ℝ → Bool}
    (hL : 0 < L) (hu : 0 < u)
    (hroot : ∃ k ≤ L, f k ≠ 0 ∧ (f k).natDegree ≤ L ∧ (f k).eval u = 0)
    (haccept : ∀ y : ℝ, 0 < y → (accept y = true ↔ u ≤ y)) :
    u ≤ selected L f accept ∧ selected L f accept ≤ 2*u := by
  obtain ⟨w,hw,hlo',hhi'⟩ := nearby hL hu hroot
  have hwpos : 0 < w := hu.trans_le hlo'
  have hw' : w ∈ accepted L f accept :=
    mem_filter.mpr ⟨hw, hwpos, (haccept w hwpos).mpr hlo'⟩
  have hn : (accepted L f accept).Nonempty := ⟨w,hw'⟩
  rw [selected, dite_eq_left hn]
  obtain ⟨_,hpos,hacc⟩ := mem_filter.mp (min'_mem _ hn)
  exact ⟨(haccept _ hpos).mp hacc,(min'_le _ w hw').trans hhi'⟩

/-- Doubling the list handles strict tests at the algebraic threshold. -/
def strictThresholds (L : ℕ) (f : ℕ → Poly) : Finset ℝ :=
  thresholds L f ∪ (thresholds L f).image (fun x => 2*x)

def acceptedStrict (L : ℕ) (f : ℕ → Poly) (accept : ℝ → Bool) : Finset ℝ :=
  (strictThresholds L f).filter (fun y => 0 < y ∧ accept y = true)

def selectedStrict (L : ℕ) (f : ℕ → Poly) (accept : ℝ → Bool) : ℝ :=
  if h : (acceptedStrict L f accept).Nonempty then (acceptedStrict L f accept).min' h else 0

/-- Both a strict and a non-strict test are allowed. Only positive arguments
are needed and no condition is imposed on the answer at the threshold. -/
theorem select_strict_bounds {f : ℕ → Poly} {accept : ℝ → Bool}
    (hL : 0 < L) (hu : 0 < u)
    (hroot : ∃ k ≤ L, f k ≠ 0 ∧ (f k).natDegree ≤ L ∧ (f k).eval u = 0)
    (hsound : ∀ y : ℝ, 0 < y → accept y = true → u ≤ y)
    (hcomplete : ∀ y : ℝ, u < y → accept y = true) :
    u ≤ selectedStrict L f accept ∧ selectedStrict L f accept ≤ 2*u := by
  obtain ⟨w,hw,hlo,hhi⟩ := nearby hL hu hroot
  have hgood : ∃ z ∈ strictThresholds L f, u < z ∧ z ≤ 2*u := by
    rcases hlo.eq_or_lt with e | h
    · exact ⟨2*w,Finset.mem_union.mpr (Or.inr (mem_image.mpr ⟨w,hw,rfl⟩)),
        by linarith,by linarith⟩
    · exact ⟨w,Finset.mem_union.mpr (Or.inl hw),h,hhi⟩
  obtain ⟨z,hz,hl,hr⟩ := hgood
  have hz' : z ∈ acceptedStrict L f accept :=
    mem_filter.mpr ⟨hz, hu.trans hl, hcomplete z hl⟩
  have hn : (acceptedStrict L f accept).Nonempty := ⟨z,hz'⟩
  rw [selectedStrict, dite_eq_left hn]
  obtain ⟨_,hpos,hacc⟩ := mem_filter.mp (min'_mem _ hn)
  exact ⟨hsound _ hpos hacc,(min'_le _ z hz').trans hr⟩

end SignBudget.Pencil
