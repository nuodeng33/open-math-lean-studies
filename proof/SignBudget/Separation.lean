module

public import SignBudget.Obstruction

@[expose] public section

set_option autoImplicit false

open Set Polynomial Filter Topology
open scoped Polynomial
noncomputable section
namespace SignBudget

set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

namespace Four

/-- The seventeenth coefficient can be arbitrarily large.
Only the remainder on division by this polynomial is controlled. -/
def Z : Poly := X^16 - C 8*X^14 + C 28*X^12 - C 56*X^10 + C 70*X^8
    - C 56*X^6 + C 28*X^4 - C 8*X^2 + 1

def hermite : Poly := C 429*X^15 - C 3465*X^13 + C 12285*X^11 - C 25025*X^9
    + C 32175*X^7 - C 27027*X^5 + C 15015*X^3 - C 6435*X

def cut (p : Poly) : Poly := p - C (p.coeff 16)*Z

theorem Z_eq : Z = ((X:Poly)^2-1)^8 := by
  simp only [Z,map_ofNat]
  ring

theorem hermite_deg : hermite.natDegree ≤ 15 := by
  unfold hermite
  compute_degree!

theorem cut_deg (p : Poly) (dp : p.natDegree ≤ 16) : (cut p).natDegree ≤ 15 := by
  have d : (cut p).natDegree ≤ 16 := by
    refine (natDegree_sub_le _ _).trans (max_le dp ((natDegree_C_mul_le _ _).trans ?_))
    unfold Z
    compute_degree!
  have hz : (cut p).coeff 16 = 0 := by
    norm_num [cut,Z,coeff_sub,coeff_add,coeff_C_mul,coeff_X_pow,coeff_one]
  by_contra! h
  have eq : (cut p).natDegree = 16 := by omega
  have hn : cut p ≠ 0 := by intro he; simp [he] at eq
  rw [← eq] at hz
  exact leadingCoeff_ne_zero.mpr hn hz

/-- The homogeneous obstruction after cancellation of the common
factor b. Its value at b = 0 controls the unbounded case. -/
def scaled (w : ℕ → ℝ) (a b : ℝ) : ℝ :=
  32768*a^8*(w 7)
  - 16384*a^7*(w 15)*(70*a + b*w 8)
  - 16384*a^7*(-8*a + b*w 14)*(w 9)
  + 12288*a^6*b*(w 15)^2*b*(w 9)
  - 16384*a^7*(w 13)*(-56*a + b*w 10)
  + 24576*a^6*(w 15)*(-8*a + b*w 14)*(-56*a + b*w 10)
  - 10240*a^5*b^2*(w 15)^3*(-56*a + b*w 10)
  - 16384*a^7*(28*a + b*w 12)*(w 11)
  + 24576*a^6*(w 15)*b*(w 13)*b*(w 11)
  + 12288*a^6*(-8*a + b*w 14)^2*(w 11)
  - 30720*a^5*b*(w 15)^2*(-8*a + b*w 14)*b*(w 11)
  + 8960*a^4*b^3*(w 15)^4*b*(w 11)
  + 12288*a^6*(w 15)*(28*a + b*w 12)^2
  + 24576*a^6*(-8*a + b*w 14)*(w 13)*(28*a + b*w 12)
  - 30720*a^5*b*(w 15)^2*b*(w 13)*(28*a + b*w 12)
  - 30720*a^5*(w 15)*(-8*a + b*w 14)^2*(28*a + b*w 12)
  + 35840*a^4*b^2*(w 15)^3*(-8*a + b*w 14)*(28*a + b*w 12)
  - 8064*a^3*b^4*(w 15)^5*(28*a + b*w 12)
  + 4096*a^6*b^2*(w 13)^3
  - 30720*a^5*(w 15)*(-8*a + b*w 14)*b^2*(w 13)^2
  + 17920*a^4*b^2*(w 15)^3*b^2*(w 13)^2
  - 10240*a^5*(-8*a + b*w 14)^3*(w 13)
  + 53760*a^4*b*(w 15)^2*(-8*a + b*w 14)^2*b*(w 13)
  - 40320*a^3*b^3*(w 15)^4*(-8*a + b*w 14)*b*(w 13)
  + 7392*a^2*b^5*(w 15)^6*b*(w 13)
  + 8960*a^4*(w 15)*(-8*a + b*w 14)^4
  - 26880*a^3*b^2*(w 15)^3*(-8*a + b*w 14)^3
  + 22176*a^2*b^4*(w 15)^5*(-8*a + b*w 14)^2
  - 6864*a*b^6*(w 15)^7*(-8*a + b*w 14)
  + 715*b^8*(w 15)^9

theorem scaled_eq (p : Poly) (b : ℝ) :
    b * scaled (cut p).coeff (b*p.coeff 16) b = b^9 * obstructionAt p := by
  unfold scaled obstructionAt obstruction
  norm_num [cut,Z,coeff_sub,coeff_add,coeff_C_mul,coeff_X_pow,coeff_one]
  ring

def quartic (a t : ℝ) :=
  715 * (t^4 - (2832/845)*a^2*t^2)^2 +
  (697430016/120835) * (a^2*t^2 - (115850/56757)*a^4)^2 +
  (34068475166720/1371646419)*a^8

theorem scaled_hermite (a b : ℝ) :
    scaled hermite.coeff a b = 429 * quartic a (429*b) := by
  unfold scaled quartic
  norm_num [hermite,coeff_sub,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X]
  ring

theorem ref_positive (a b : ℝ) (h : |a| + b = 1) :
    0 < scaled hermite.coeff a b := by
  rw [scaled_hermite]
  by_cases ha : a = 0
  · have hb : b = 1 := by simpa [ha] using h
    norm_num [quartic,ha,hb]
  · unfold quartic
    positivity

theorem scaled_continuous :
    Continuous (fun x : (ℕ → ℝ) × (ℝ × ℝ) => scaled x.1 x.2.1 x.2.2) := by
  unfold scaled
  fun_prop

-- The argument also applies to other continuous homogeneous tests.
section
variable (hermite : Poly) (cut : Poly → Poly) (scaled : (ℕ → ℝ) → ℝ → ℝ → ℝ)
variable (ref_positive : ∀ a b : ℝ, |a| + b = 1 → 0 < scaled (fun i => hermite.coeff i) a b) (scaled_continuous : Continuous (fun x : (ℕ → ℝ) × (ℝ × ℝ) => scaled x.1 x.2.1 x.2.2)) (scaled_eq : ∀ p : Poly, ∀ b : ℝ, b * scaled (fun i => (cut p).coeff i) (b*p.coeff 16) b = b^9 * obstructionAt p)
include scaled scaled_eq ref_positive scaled_continuous in
private theorem separate_general : ∃ U ∈ 𝓝 (fun i => hermite.coeff i), ∀ p, Feasible 4 p → (fun i => (cut p).coeff i) ∉ U := by
  let K := (Icc ((-1:ℝ), (0:ℝ)) (1,1)) ∩ {y : ℝ × ℝ | |y.1| + y.2 = 1}
  have hc : IsCompact K :=
    isCompact_Icc.inter_right (isClosed_eq (by fun_prop) (by fun_prop))
  let V := {x : (ℕ → ℝ) × (ℝ × ℝ) | 0 < scaled x.1 x.2.1 x.2.2}
  have ho : IsOpen V := isOpen_lt continuous_const scaled_continuous
  have hs : ({fun i => hermite.coeff i} : Set (ℕ → ℝ)) ×ˢ K ⊆ V := by
    rintro ⟨w,a,b⟩ ⟨hw,hk⟩
    change w = (fun i => hermite.coeff i) at hw
    subst w
    exact ref_positive a b hk.2
  obtain ⟨U,W,hU,_,hu,hw,ht⟩ := generalized_tube_lemma isCompact_singleton hc ho hs
  refine ⟨U,hU.mem_nhds (hu (mem_singleton _)),?_⟩
  intro p hp hu'
  let b := (|p.coeff 16|+1)⁻¹
  have hb : 0 < b := by unfold b; positivity
  have he : |b*p.coeff 16| + b = 1 := by
    rw [abs_mul, abs_of_pos hb]
    conv_lhs => rhs; rw [← mul_one b]
    rw [← mul_add]
    exact inv_mul_cancel₀ (by positivity)
  have hk : (b*p.coeff 16,b) ∈ K := by
    have hx := abs_nonneg (b*p.coeff 16)
    have ha := abs_le.mp (show |b*p.coeff 16| ≤ 1 by linarith)
    exact ⟨⟨⟨ha.1,hb.le⟩,ha.2,by linarith⟩,he⟩
  have hp' : 0 < scaled (cut p).coeff (b*p.coeff 16) b :=
    ht (show ((fun i => (cut p).coeff i),b*p.coeff 16,b) ∈ U ×ˢ W from ⟨hu',hw hk⟩)
  have contradiction := mul_pos hb hp'
  rw [scaled_eq, necessary hp, mul_zero] at contradiction
  exact lt_irrefl _ contradiction

end

/-- No four-product output approaches the Hermite remainder after
subtracting its leading multiple of the even endpoint factor. -/
theorem separated : ∃ U ∈ 𝓝 (fun i => hermite.coeff i), ∀ p, Feasible 4 p → (fun i => (cut p).coeff i) ∉ U :=
  separate_general hermite cut scaled ref_positive scaled_continuous scaled_eq

end Four
end SignBudget
