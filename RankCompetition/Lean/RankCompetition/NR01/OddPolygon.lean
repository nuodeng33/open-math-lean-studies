module

public import RankCompetition.NR01.Model
public import RankCompetition.NR01.Odd

/-!
# Linear coordinates on the column span of the polygon slack matrix

Reversing the row order makes the matrix symmetric. Two outer rows and a
symmetric pair of middle rows recover the homogeneous mass and the complex point by linear maps.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Real
namespace RankCompetition.NR01.Odd.Gon

variable {n : ℕ}

def ray (i : Fin n) : ℝ := 2 * (i.val : ℝ) * theta n
def axis (i : Fin n) : ℝ := ray i + theta n
def root (i : Fin n) : ℂ := Complex.exp ((ray i : ℂ) * Complex.I)
def G (i j : Fin n) : ℝ := cos (theta n) - cos (axis i + ray j)

theorem symm (i j : Fin n) : G i j = G j i := by
  unfold G axis
  congr 2
  ring

theorem theta_lt (hn : 3 ≤ n) : theta n < π / 2 := by
  have h : (2 : ℝ) < n := by exact_mod_cast hn
  exact div_lt_div_of_pos_left pi_pos (by norm_num) h

theorem cos_pos (hn : 3 ≤ n) : 0 < cos (theta n) :=
  cos_pos_of_mem_Ioo ⟨by linarith [positive_step (n := n) (by omega), pi_pos], theta_lt hn⟩

theorem sin_pos (hn : 3 ≤ n) : 0 < sin (theta n) :=
  sin_pos_of_pos_of_lt_pi (positive_step (by omega)) (by linarith [theta_lt hn, pi_pos])

theorem rev_axis (i : Fin n) : axis i.rev = 2 * π - (ray i + theta n) := by
  have h := full_turn (n := n) (Nat.zero_lt_of_lt i.isLt)
  have hval : (i.rev.val : ℝ) = (n : ℝ) - ((i.val : ℝ)+1) := by
    rw [Fin.val_rev, Nat.cast_sub (by omega)]
    push_cast
    rfl
  unfold axis ray
  rw [hval]
  linear_combination 2 * h

theorem rev_entry (i j : Fin n) : slack n i.rev j = G i j := by
  have he : entry n (2 * i.rev.val + 1) (2 * j.val) =
      cos (theta n) - cos (axis i.rev - ray j) := by
    unfold entry axis ray
    push_cast
    congr 2
    ring
  rw [slack, he, rev_axis, sub_sub, cos_two_pi_sub]
  rfl

theorem root_power (i : Fin n) :
    root i = Complex.exp (2 * (π : ℂ) * Complex.I / n) ^ i.val := by
  rw [← Complex.exp_natCast_mul]
  unfold root ray theta
  push_cast
  congr 1
  ring

theorem is_root (i : Fin n) : root i ^ n = 1 := by
  have hn := (Nat.zero_lt_of_lt i.isLt).ne'
  rw [root_power, ← pow_mul, Nat.mul_comm, pow_mul,
    (Complex.isPrimitiveRoot_exp n hn).pow_eq_one, one_pow]

theorem root_inj (n : ℕ) : Function.Injective (@root n) := by
  intro i j e
  rw [root_power,root_power] at e
  exact Fin.ext ((Complex.isPrimitiveRoot_exp n (Nat.zero_lt_of_lt i.isLt).ne').pow_inj
    i.isLt j.isLt e)

@[simp] theorem root_re (j : Fin n) : (root j).re = cos (ray j) :=
  Complex.exp_ofReal_mul_I_re _

@[simp] theorem root_im (j : Fin n) : (root j).im = sin (ray j) :=
  Complex.exp_ofReal_mul_I_im _

def column (j : Fin n) : Fin n → ℝ := fun i => G i j
def hull (n : ℕ) := Submodule.span ℝ (Set.range (@column n))

theorem column_mem (j : Fin n) : column j ∈ hull n :=
  Submodule.subset_span ⟨j,rfl⟩

variable [NeZero n]

def mid (n : ℕ) [NeZero n] : Fin n := ⟨n/2, by have := NeZero.ne n; omega⟩

theorem mid_axis (hn : Odd n) : axis (mid n) = π := by
  have hmid : 2 * (mid n).val + 1 = n := by
    obtain ⟨k,e⟩ := hn
    change 2 * (n/2) + 1 = n
    omega
  have hc : 2 * ((mid n).val : ℝ) + 1 = (n:ℝ) := by exact_mod_cast hmid
  unfold axis ray
  rw [← add_one_mul, hc]
  exact full_turn hn.pos

theorem column_mid (hn : Odd n) (j : Fin n) :
    column j (mid n) = cos (theta n) + cos (ray j) := by
  unfold column G
  rw [mid_axis hn, add_comm π, cos_add_pi, sub_neg_eq_add]

theorem column_first (j : Fin n) :
    column j 0 = cos (theta n) - (cos (theta n) * cos (ray j) -
      sin (theta n) * sin (ray j)) := by
  have ha : axis (0 : Fin n) = theta n := by simp [axis, ray]
  unfold column G
  rw [ha, cos_add]

theorem column_last (j : Fin n) :
    column j (0 : Fin n).rev = cos (theta n) - (cos (theta n) * cos (ray j) +
      sin (theta n) * sin (ray j)) := by
  have ha : ray (0 : Fin n) = 0 := by simp [ray]
  unfold column G
  rw [rev_axis, ha, zero_add, cos_add, cos_two_pi_sub, sin_two_pi_sub]
  ring

def beta (n : ℕ) [NeZero n] : ℝ := -cos (axis (mid n))

theorem beta_pos (h3 : 3 ≤ n) : 0 < beta n := by
  unfold beta
  by_cases h : Odd n
  · rw [mid_axis h, cos_pi]
    norm_num
  · have hm : 2 * (mid n).val = n := by
      obtain ⟨k,hk⟩ := Nat.not_odd_iff_even.mp h
      change 2 * (n/2) = n
      omega
    have hc : 2 * ((mid n).val : ℝ) = (n:ℝ) := by exact_mod_cast hm
    rw [axis, ray, hc, full_turn (by omega), add_comm π, cos_add_pi, neg_neg]
    exact cos_pos h3

theorem mid_pos (h3 : 3 ≤ n) : 0 < column (0 : Fin n) (mid n) := by
  have hb := beta_pos h3
  have hz : ray (0 : Fin n) = 0 := by simp [ray]
  unfold beta at hb
  rw [column, G, hz, add_zero]
  exact sub_pos.mpr (by linarith [cos_pos h3])

theorem column_center (j : Fin n) :
    column j (mid n) + column j (mid n).rev =
      2 * cos (theta n) + 2 * beta n * cos (ray j) := by
  unfold column G beta
  rw [rev_axis, cos_add, cos_add (2 * π - _), cos_two_pi_sub, sin_two_pi_sub]
  unfold axis
  ring

def mass (n : ℕ) [NeZero n] : (Fin n → ℝ) →ₗ[ℝ] ℝ where
  toFun y := (beta n * (y 0 + y (0 : Fin n).rev) +
      cos (theta n) * (y (mid n) + y (mid n).rev)) / (2 * cos (theta n) * (beta n + cos (theta n)))
  map_add' _ _ := by simp only [Pi.add_apply]; ring
  map_smul' _ _ := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

def point (n : ℕ) [NeZero n] : (Fin n → ℝ) →ₗ[ℝ] ℂ where
  toFun y := ⟨mass n y - (y 0 + y (0 : Fin n).rev) / (2 * cos (theta n)),
    (y 0 - y (0 : Fin n).rev) / (2 * sin (theta n))⟩
  map_add' _ _ := by
    apply Complex.ext <;> simp only [Pi.add_apply, map_add, Complex.add_re, Complex.add_im] <;> ring
  map_smul' _ _ := by
    apply Complex.ext <;> simp only [Pi.smul_apply, map_smul, smul_eq_mul,
      RingHom.id_apply, Complex.smul_re, Complex.smul_im] <;> ring

theorem mass_column (h3 : 3 ≤ n) (j : Fin n) : mass n (column j) = 1 := by
  simp only [mass, LinearMap.coe_mk, AddHom.coe_mk, column_first, column_last, column_center]
  have := cos_pos h3
  have := beta_pos h3
  apply (div_eq_iff (by positivity)).mpr
  ring

theorem point_column (h3 : 3 ≤ n) (j : Fin n) : point n (column j) = root j := by
  apply Complex.ext
  · simp only [point, LinearMap.coe_mk, AddHom.coe_mk, mass_column h3,
      column_first, column_last, root_re]
    have := cos_pos h3
    field_simp
    ring
  · simp only [point, LinearMap.coe_mk, AddHom.coe_mk, column_first, column_last, root_im]
    have := sin_pos h3
    apply (div_eq_iff (by positivity)).mpr
    ring

theorem coordinates (h3 : 3 ≤ n) {y : Fin n → ℝ} (hy : y ∈ hull n)
    (i : Fin n) : y i = cos (theta n) * mass n y -
      cos (axis i) * (point n y).re + sin (axis i) * (point n y).im := by
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j,rfl⟩ := hx
    rw [point_column h3, mass_column h3, root_re, root_im]
    unfold column G
    rw [cos_add]
    ring
  | zero => simp
  | add x y _ _ hx hy =>
    simp only [Pi.add_apply, map_add, Complex.add_re, Complex.add_im]
    rw [hx,hy]
    ring
  | smul a x _ hx =>
    simp only [Pi.smul_apply, map_smul, Complex.smul_re, Complex.smul_im, smul_eq_mul]
    rw [hx]
    ring

theorem nonnegative_zero (h3 : 3 ≤ n)
    {y : Fin n → ℝ} (hy : y ∈ hull n) (hp : ∀ i, 0 ≤ y i) (hm : mass n y = 0) :
    y = 0 := by
  have hc := cos_pos h3
  have hb := beta_pos h3
  have hmass := hm
  simp only [mass, LinearMap.coe_mk, AddHom.coe_mk] at hmass
  have he := (div_eq_zero_iff.mp hmass).resolve_right (by positivity)
  have hsum := (add_eq_zero_iff_of_nonneg (mul_nonneg hb.le (add_nonneg (hp _) (hp _)))
    (mul_nonneg hc.le (add_nonneg (hp _) (hp _)))).mp he
  have hzero := (mul_eq_zero.mp hsum.1).resolve_left hb.ne'
  have h0 := (add_eq_zero_iff_of_nonneg (hp _) (hp _)).mp hzero
  have hp0 : point n y = 0 := by
    apply Complex.ext <;> simp [point, hm, h0.1, h0.2]
  ext i
  rw [coordinates h3 hy i, hm, hp0]
  simp

private theorem other_axis (j : Fin n) :
    ∃ i : Fin n, cos (axis i) = cos (ray j - theta n) ∧
      sin (axis i) = -sin (ray j - theta n) := by
  by_cases hj : j.val = 0
  · exact ⟨0, by simp [axis, ray, hj], by simp [axis, ray, hj]⟩
  let i : Fin n := ⟨n - j.val, by omega⟩
  have hv : (i.val : ℝ) = n - (j.val : ℝ) := by
    change ((n - j.val : ℕ) : ℝ) = _
    rw [Nat.cast_sub j.isLt.le]
  have haxis : axis i = 2 * π - (ray j - theta n) := by
    unfold axis ray
    rw [hv]
    linear_combination 2 * full_turn (n := n) (Nat.pos_of_ne_zero (NeZero.ne n))
  exact ⟨i, by rw [haxis, cos_two_pi_sub], by rw [haxis, sin_two_pi_sub]⟩

private def along (j : Fin n) (z : ℂ) : ℝ := cos (ray j) * z.re + sin (ray j) * z.im
private def across (j : Fin n) (z : ℂ) : ℝ := cos (ray j) * z.im - sin (ray j) * z.re

private theorem two_forms (h3 : 3 ≤ n) (j : Fin n) :
    ∃ i k : Fin n, ∀ y ∈ hull n,
      y i = cos (theta n) * (mass n y - along j (point n y)) -
        sin (theta n) * across j (point n y) ∧
      y k = cos (theta n) * (mass n y - along j (point n y)) +
        sin (theta n) * across j (point n y) := by
  obtain ⟨k, hc, hs⟩ := other_axis j
  refine ⟨j.rev,k,fun y hy => ⟨?_,?_⟩⟩
  · rw [coordinates h3 hy, rev_axis, cos_two_pi_sub, sin_two_pi_sub, cos_add, sin_add]
    unfold along across
    ring
  · rw [coordinates h3 hy, hc, hs, cos_sub, sin_sub]
    unfold along across
    ring

/-- Normalization and the zero positions of one column determine a point
in the column span. The conclusion holds without assuming strict positivity
at the other positions. -/
theorem exposed (h3 : 3 ≤ n) (j : Fin n)
    {y : Fin n → ℝ} (hy : y ∈ hull n) (hm : mass n y = 1)
    (hz : ∀ i, column j i = 0 → y i = 0) : point n y = root j := by
  obtain ⟨i,k,h⟩ := two_forms h3 j
  obtain ⟨hci,hck⟩ := h _ (column_mem j)
  have ha : along j (root j) = 1 := by
    simp only [along, root_re, root_im]
    simpa only [sq] using Real.cos_sq_add_sin_sq (ray j)
  have hb : across j (root j) = 0 := by simp [across, mul_comm]
  rw [mass_column h3, point_column h3, ha, hb] at hci hck
  have hi := hz i (by simpa using hci)
  have hk := hz k (by simpa using hck)
  obtain ⟨e,f⟩ := h y hy
  rw [hi,hm] at e
  rw [hk,hm] at f
  have h1 : 1 - along j (point n y) = 0 := by
    apply (mul_eq_zero.mp (show cos (theta n) * (1 - along j (point n y)) = 0 by
      linarith)).resolve_left (cos_pos h3).ne'
  have h2 : across j (point n y) = 0 := by
    apply (mul_eq_zero.mp (show sin (theta n) * across j (point n y) = 0 by
      linarith)).resolve_left (sin_pos h3).ne'
  unfold along at h1
  unfold across at h2
  apply Complex.ext
  · rw [root_re]
    linear_combination -cos (ray j) * h1 - sin (ray j) * h2 -
      (point n y).re * Real.cos_sq_add_sin_sq (ray j)
  · rw [root_im]
    linear_combination -sin (ray j) * h1 + cos (ray j) * h2 -
      (point n y).im * Real.cos_sq_add_sin_sq (ray j)

omit [NeZero n] in
theorem rank_bound (n : ℕ) : (Matrix.of (@G n)).rank ≤ 3 := by
  let A : Matrix (Fin n) (Fin 3) ℝ :=
    Matrix.of fun i => ![cos (theta n), -cos (axis i), sin (axis i)]
  let B : Matrix (Fin 3) (Fin n) ℝ :=
    Matrix.of fun i j => ![(1:ℝ), cos (ray j), sin (ray j)] i
  have he : Matrix.of (@G n) = A * B := by
    ext i j
    simp [G, Matrix.mul_apply, A, B, Fin.sum_univ_succ, Real.cos_add]
    ring
  rw [he]
  simpa using (Matrix.rank_mul_le_left A B).trans (Matrix.rank_le_card_width A)

end RankCompetition.NR01.Odd.Gon
