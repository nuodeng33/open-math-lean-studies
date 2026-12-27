import FirstPoleWideRatio
import FirstPoleRelation

/-! The quotient column can be normalized by the square of the quartic shift. This keeps its sixth entry nonzero even when the original sixth coefficient specializes to zero. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 2700000
set_option maxRecDepth 20000


namespace Quartic
variable {K : Type} [Field K]

variable {A : ValuationSubring K}

theorem vertical_norm {f w j R S C₀ D ρ t s : K} {d : ResidueField A}
    (pole : 1<A.valuation t) (big : A.valuation t < A.valuation s)
    (r : A.valuation (R/ρ)≤1) (p : A.valuation (S/ρ)≤1)
    (a : A.valuation (C₀/ρ)≤1) (b : reads A (D/ρ) d)
    (x : A.valuation (s*w/ρ)≤1) (l : A.valuation j≤1)
    (eq : f+w*j=(t/s)^2*R+(t/s)*S-(t^2/s)*((t/s)*C₀+3*D)) :
    reads A (s*f/ρ/t^2) (-3*d) := by
  have tp := zero_lt_one.trans pole
  have tn := A.valuation.ne_zero_iff.mp tp.ne'
  have sn := A.valuation.ne_zero_iff.mp (tp.trans big).ne'
  have si : A.valuation s⁻¹<1 := by rw [map_inv₀];exact inv_lt_one_of_one_lt₀ (pole.trans big)
  have ti : A.valuation t⁻¹<1 := by rw [map_inv₀];exact inv_lt_one_of_one_lt₀ pole
  have z : A.valuation (t/s)<1 := by rw [map_div₀];exact (div_lt_one₀ (tp.trans big)).mpr big
  have identity : s*f/ρ/t^2=s⁻¹*(R/ρ)+t⁻¹*(S/ρ)-((t/s)*(C₀/ρ)+3*(D/ρ))-
      t⁻¹*t⁻¹*((s*w/ρ)*j) := by
    rw [eq_sub_of_add_eq eq]
    by_cases e : ρ=0
    · simp [e]
    field_simp
  rw [identity]
  have y := reads.of_lt ti
  have m := ((reads.of_lt si).mul (reads.of_le r)).add (y.mul (reads.of_le p))
  have q := ((reads.of_lt z).mul (reads.of_le a)).add (triple b)
  have v := (y.mul y).mul ((reads.of_le x).mul (reads.of_le l))
  simpa only [zero_mul,zero_add,zero_sub,sub_zero,neg_mul] using (m.sub q).sub v

theorem upper_regular {r v w : CubicRow K} {x s b : K}
    (h : r.equation x (x*s) b) (j : v.equation x (x*s) b) (k : w.equation x (x*s) b)
    (f : r.Integral A) (g : v.Integral A) (l : w.Integral A)
    (hs : 1<A.valuation s) (d : r.d=1) (dz : red A v.d=0) (dn : red A w.d≠0)
    (zz : red A r.z≠0) (v0 : red A v.z=0) (w0 : red A w.z=0) (en : red A v.e≠0) :
    A.valuation (x*s)≤1 ∧ A.valuation x<1 ∧ A.valuation b≤1 ∧ red A v.q=0 := by
  have hx : A.valuation x≤1 := by
    by_contra! hx
    have q := CubicRow.high_plane h j k f g l d hx
    rw [dz,v0,w0,zero_mul,zero_mul,sub_zero,sub_zero,zero_sub,mul_zero] at q
    exact (mul_ne_zero en (neg_ne_zero.mpr (mul_ne_zero dn zz))) q
  have hb : A.valuation b≤1 := by
    by_contra! hb
    have q := h.steep k f l d hx hb
    rw [w0] at q
    exact (mul_ne_zero dn zz) q.symm
  have ha := h.bound f d hx hb
  have tiny := tiny_factor zero_lt_one hs (by rw [mul_comm];exact ha : A.valuation (s*x)≤1)
  have zero := j.small g tiny ha hb
  rw [v0,dz,mul_zero,mul_zero,add_zero,sub_zero] at zero
  exact ⟨ha,tiny,hb,zero⟩

#print axioms vertical_norm
#print axioms upper_regular
end Quartic
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
