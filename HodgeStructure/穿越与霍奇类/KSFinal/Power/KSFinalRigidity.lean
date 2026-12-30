import KSFinalThirtyTwo

namespace KSFinal
noncomputable section

variable {K A I : Type*} [Field K] [Ring A] [Algebra K A]


private theorem double_cancel (K : Type*) [Field K] [Algebra K A] [Invertible (2 : K)]
    {x : A} (h : x+x=0) : x=0 := by
  have hh : (2 : K) • x = 0 := by rw [two_smul]; exact h
  exact (smul_eq_zero.mp hh).resolve_left (Invertible.ne_zero _)

/-- A square root of minus one cannot be shifted by a commuting
    term fixed by a symmetry that reverses that root. -/
theorem no_shift (K : Type*) [Field K] [Algebra K A] [Invertible (2 : K)]
    (r z a : A) (ha : IsUnit a) (hr : r*r = -1) (hj : (r+z)*(r+z) = -1)
    (hz : z*r = r*z) (har : a*r = -(r*a)) (haz : a*z = z*a) : z = 0 := by
  have cap : a*(r+z) = (-r+z)*a := by rw [mul_add, har, haz, add_mul,neg_mul]
  have hm : (-r+z)*(-r+z) = -1 := by
    apply ha.mul_right_cancel
    rw [mul_assoc, ← cap, ← mul_assoc, ← cap, mul_assoc, hj,mul_neg,neg_mul,mul_one,one_mul]
  have h : r*z + r*z + z*z = 0 := by
    rw [add_mul,mul_add,mul_add,hr,hz] at hj
    calc
      _ = ((-1 : A) + r*z + (r*z + z*z)) + 1 := by abel
      _ = _ := by rw [hj,neg_add_cancel]
  have h' : -(r*z + r*z) + z*z = 0 := by
    rw [add_mul,mul_add,mul_add,neg_mul_neg,hr,neg_mul,mul_neg,hz] at hm
    calc
      _ = ((-1 : A) + -(r*z) + (-(r*z) + z*z)) + 1 := by abel
      _ = _ := by rw [hm,neg_add_cancel]
  have hh := add_right_cancel (h.trans h'.symm)
  have hzero : r*z = 0 := double_cancel K (double_cancel K
    ((congrArg (· + (r*z + r*z)) hh).trans (neg_add_cancel _)))
  have hh0 := congrArg (r * ·) hzero
  rw [← mul_assoc,hr, neg_mul,one_mul,mul_zero,neg_eq_zero] at hh0
  exact hh0

variable [Invertible (2 : K)]

/-- The infinitesimal action on the oriented two-plane determines the
    complex structure on the whole module, including all multiplicity spaces. -/
theorem generator_rigid (c : K) (hc : c ≠ 0) (a b J : A)
    (ha : a*a = c • (1:A)) (hb : b*b = c • (1:A)) (hab : a*b = -(b*a))
    (hJ : J*J = -1) (hJa : J*a - a*J = -(b+b)) (hJb : J*b - b*J = a+a) :
    J = c⁻¹ • (a*b) := by
  let r := c⁻¹ • (a*b)
  have ua : IsUnit a := by
    rw [isUnit_iff_exists]
    exact ⟨c⁻¹ • a,by rw [mul_smul_comm, ha, inv_smul_smul₀ hc],
      by rw [smul_mul_assoc,ha,inv_smul_smul₀ hc]⟩
  have hra : r*a = -b := by
    dsimp [r]
    rw [smul_mul_assoc,hab,neg_mul,mul_assoc,ha,mul_smul_comm,mul_one,
      smul_neg, inv_smul_smul₀ hc]
  have har : a*r = b := by
    dsimp [r]
    rw [mul_smul_comm, ← mul_assoc, ha,smul_mul_assoc,one_mul,inv_smul_smul₀ hc]
  have hrb : r*b = a := by
    dsimp [r]
    rw [smul_mul_assoc,mul_assoc,hb,mul_smul_comm,mul_one,inv_smul_smul₀ hc]
  have hbr : b*r = -a := by
    dsimp [r]
    rw [mul_smul_comm,hab,mul_neg,← mul_assoc,hb,smul_mul_assoc,one_mul,
      smul_neg,inv_smul_smul₀ hc]
  have hr : r*r = -1 := by
    calc
      _ = c⁻¹ • (r*a*b) := by rw [mul_assoc,mul_smul_comm]
      _ = _ := by rw [hra,neg_mul,hb,smul_neg,inv_smul_smul₀ hc]
  have hza : (J-r)*a = a*(J-r) := by
    rw [sub_mul,mul_sub,hra,har]
    rw [sub_eq_iff_eq_add.mp hJa]
    abel
  have hzb : (J-r)*b = b*(J-r) := by
    rw [sub_mul,mul_sub,hrb,hbr]
    rw [sub_eq_iff_eq_add.mp hJb]
    abel
  have hzr : (J-r)*r = r*(J-r) := by
    change (J-r)*(c⁻¹ • (a*b)) = (c⁻¹ • (a*b))*(J-r)
    rw [mul_smul_comm,smul_mul_assoc,← mul_assoc,hza,mul_assoc,hzb,mul_assoc]
  exact sub_eq_zero.mp (no_shift K r (J-r) a ua hr (by rw [show r+(J-r)=J by abel,hJ])
    hzr (by rw [har,hra,neg_neg]) hza.symm)

end
end KSFinal
