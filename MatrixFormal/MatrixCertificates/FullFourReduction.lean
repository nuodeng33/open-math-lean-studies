import Mathlib.Tactic

/-! Exact reductions for the four-stage inverse characteristic problem.
The main equivalence below retains two scalar equations and positivity.
It does not claim existence of their common zero.
-/
namespace MatrixCertificates.FullFour

structure Coeffs where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  ab : ℝ
  ac : ℝ
  ad : ℝ
  bc : ℝ
  bd : ℝ
  cd : ℝ
  abc : ℝ
  abd : ℝ
  acd : ℝ
  bcd : ℝ

/-- Four elementary-symmetric coefficient equations of the principal-minor
expansion, with the determinant of the unscaled normalized matrix equal to 24. -/
def system (p : Coeffs) (x y z w : ℝ) : Prop :=
  p.a*x + p.b*y + p.c*z + p.d*w = 4 ∧
  p.ab*x*y + p.ac*x*z + p.ad*x*w + p.bc*y*z + p.bd*y*w + p.cd*z*w = 6 ∧
  p.abc*x*y*z + p.abd*x*y*w + p.acd*x*z*w + p.bcd*y*z*w = 4 ∧
  24*x*y*z*w = 1

noncomputable section

def productTarget (y z : ℝ) := 1 / (24*y*z)
def traceTarget (p : Coeffs) (y z : ℝ) := 4 - p.b*y - p.c*z
def cubeTarget (p : Coeffs) (y z : ℝ) := (4 - (p.abd*y + p.acd*z)*productTarget y z) / (y*z)
def pivot (p : Coeffs) := p.a*p.bcd - p.d*p.abc
def leftNum (p : Coeffs) (y z : ℝ) := traceTarget p y z*p.bcd - p.d*cubeTarget p y z
def rightNum (p : Coeffs) (y z : ℝ) := p.a*cubeTarget p y z - p.abc*traceTarget p y z

def twoEquations (p : Coeffs) (y z : ℝ) : Prop :=
  leftNum p y z * rightNum p y z = productTarget y z * (pivot p)^2 ∧
  (p.ab*y + p.ac*z)*leftNum p y z + (p.bd*y + p.cd*z)*rightNum p y z =
    (6 - p.bc*y*z - p.ad*productTarget y z) * pivot p

private lemma reduced_system (p : Coeffs) (x y z w : ℝ) (hy : y ≠ 0) (hz : z ≠ 0) :
    system p x y z w ↔
    x*w = productTarget y z ∧ p.a*x + p.d*w = traceTarget p y z ∧
    p.abc*x + p.bcd*w = cubeTarget p y z ∧
    (p.ab*y + p.ac*z)*x + (p.bd*y + p.cd*z)*w =
      6 - p.bc*y*z - p.ad*productTarget y z := by
  have hp : 24*x*y*z*w = 1 ↔ x*w = productTarget y z := by
    unfold productTarget
    rw [eq_div_iff (by simp [hy, hz])]
    constructor <;> intro h <;> linarith only [h]
  constructor
  · rintro ⟨ht, h2, h3, h4⟩
    have hw := hp.mp h4
    refine ⟨hw, by unfold traceTarget; linarith, ?_, ?_⟩
    · unfold cubeTarget
      rw [eq_div_iff (mul_ne_zero hy hz), ← hw]
      linarith only [h3]
    · rw [← hw]
      linarith only [h2]
  · rintro ⟨hw, ht, h3, h2⟩
    unfold traceTarget at ht
    unfold cubeTarget at h3
    rw [eq_div_iff (mul_ne_zero hy hz), ← hw] at h3
    rw [← hw] at h2
    exact ⟨by linarith only [ht], by linarith only [h2], by linarith only [h3], hp.mpr hw⟩

/-- On each nonsingular Cramer chart, only two real parameters remain. -/
theorem positive_system_iff (p : Coeffs) (y z : ℝ) (hy : 0 < y) (hz : 0 < z)
    (hδ : pivot p ≠ 0) :
    (∃ x w : ℝ, 0 < x ∧ 0 < w ∧ system p x y z w) ↔
    0 < leftNum p y z / pivot p ∧ 0 < rightNum p y z / pivot p ∧ twoEquations p y z := by
  constructor
  · rintro ⟨x, w, hx, hw, hsys⟩
    obtain ⟨hp, ht, h3, h2⟩ := (reduced_system p x y z w hy.ne' hz.ne').mp hsys
    have hl : leftNum p y z = x * pivot p := by
      unfold leftNum pivot
      rw [← ht, ← h3]
      ring
    have hr : rightNum p y z = w * pivot p := by
      unfold rightNum pivot
      rw [← ht, ← h3]
      ring
    refine ⟨by rwa [hl, mul_div_cancel_right₀ _ hδ], by rwa [hr, mul_div_cancel_right₀ _ hδ], ?_⟩
    unfold twoEquations
    rw [hl, hr, ← h2, ← hp]
    constructor <;> ring
  · rintro ⟨hx, hw, h1, h2⟩
    refine ⟨_, _, hx, hw, (reduced_system p _ y z _ hy.ne' hz.ne').mpr ?_⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · field_simp [hδ]
      linear_combination h1
    · field_simp [hδ]
      unfold leftNum rightNum pivot
      ring
    · field_simp [hδ]
      unfold leftNum rightNum pivot
      ring
    · field_simp [hδ]
      linear_combination h2

private lemma positive_root_after_one (a b c : ℝ) (ha : 0 < a) (h : a + b + c < 0) :
    ∃ t : ℝ, 1 < t ∧ a*t^2 + b*t + c = 0 := by
  let disc := b^2 - 4*a*c
  have negprod := mul_neg_of_pos_of_neg ha h
  have hsquare : (2*a+b)^2 < disc := by dsimp [disc]; nlinarith
  have hdisc : 0 ≤ disc := (sq_nonneg _).trans hsquare.le
  have hroot := Real.sq_sqrt hdisc
  have hb : 2*a+b < Real.sqrt disc := by
    by_contra! hn
    have hh := mul_nonneg (sub_nonneg.mpr hn)
      (show 0 ≤ 2*a+b+Real.sqrt disc by linarith [Real.sqrt_nonneg disc])
    nlinarith
  refine ⟨(Real.sqrt disc - b)/(2*a), ?_, ?_⟩
  · rw [lt_div_iff₀ (by positivity)]
    linarith
  · field_simp [ha.ne']
    dsimp [disc] at hroot ⊢
    nlinarith

/-- In the ascending Cauchy representation, the diagonal entries are
\(i+\sum_{j<i}u_{ji}-\sum_{j>i}u_{ij}\), with \(u_{ij}=c_i/(c_j-c_i)>0\).
Scaling the two endpoints always enforces trace four and determinant one. -/
theorem trace_and_product_of_transfers
    (u12 u13 u14 u23 u24 u34 : ℝ)
    (h12 : 0 < u12) (h13 : 0 < u13) (h14 : 0 < u14)
    (h23 : 0 < u23) (h24 : 0 < u24) (h34 : 0 < u34) :
    ∃ t : ℝ, 1 < t ∧
      (1-u12-u13-u14)/t + (2+u12-u23-u24)/2 +
        (3+u13+u23-u34)/3 + (4+u14+u24+u34)*t/4 = 4 ∧
      24 * (1/t) * (1/2) * (1/3) * (t/4) = 1 := by
  let a := (4+u14+u24+u34)/4
  let b := (2+u12-u23-u24)/2 + (3+u13+u23-u34)/3 - 4
  let c := 1-u12-u13-u14
  obtain ⟨t, ht, hquad⟩ := positive_root_after_one a b c
    (by dsimp [a]; positivity) (by dsimp [a,b,c]; linarith)
  have ht' : t ≠ 0 := by linarith
  refine ⟨t, ht, ?_, ?_⟩
  · dsimp [a,b,c] at hquad
    field_simp [ht']
    nlinarith only [hquad]
  · field_simp [ht']
    <;> ring

end
end MatrixCertificates.FullFour
