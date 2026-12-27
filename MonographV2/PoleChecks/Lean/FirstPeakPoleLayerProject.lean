import FirstPeakPoleLayerResponse
import FirstPeakPoleLayerMiddle

/-! Read the common equations by canceling only the scale factors. The large constant is retained through its integral reciprocal. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.PolarLayer.Weighted
open MF25.ReflectionSixthPacket Source.Calc RatJet
open MultiplicationBudget.BReflection.TransferBase64
noncomputable section
set_option maxHeartbeats 4600000
set_option maxRecDepth 48000
variable {K : Type} [Field K]

def sizeAt (s t : Side) (u v : K) := u^level s*v^level t

structure Chart (s t : Side) (u v c : K) (w : ℕ → K) (z : Fin 16 → K) : Prop where
  left : u≠0
  right : v≠0
  eqs : Constraints (fun i => factorAt s t u v i*z i)
    c (c*(sizeAt s t u v*w 6)) (sizeAt s t u v*w 4) (sizeAt s t u v^2*w 10)

variable {s t : Side} {u v c : K} {w : ℕ → K} {z : Fin 16 → K}

theorem normalized (hu : u≠0) (hv : v≠0) (h : w 0=1)
    (e : let a := advance (degree s) (degree t) u v w
      Constraints (fun i => factorAt s t u v i*z i) c (c*(a 0*a 6)) (a 0*a 4) (a 0^2*a 10)) :
    Chart s t u v c w z := by
  let a := advance (degree s) (degree t) u v w
  have p : a 0=u*v := by
    unfold a advance
    rw [h,show degree s 0=1 by cases s <;> rfl,show degree t 0=1 by cases t <;> rfl,
      pow_one,pow_one,mul_one]
  have slot (j k : ℕ) (f : ∀ s, k+degree s j=k*level s) :
      a 0^k*a j=sizeAt s t u v^k*w j := by
    rw [p,mul_pow,sizeAt,mul_pow,←pow_mul,←pow_mul,Nat.mul_comm (level s),Nat.mul_comm (level t),
      ←f s,←f t,pow_add,pow_add]
    unfold a advance
    ring
  have x : a 0*a 6=sizeAt s t u v*w 6 := by
    simpa only [pow_one] using slot 6 1 (by intro l;cases l <;> decide)
  have y : a 0*a 4=sizeAt s t u v*w 4 := by
    simpa only [pow_one] using slot 4 1 (by intro l;cases l <;> decide)
  have r := slot 10 2 (by intro l;cases l <;> decide)
  change Constraints _ _ (c*(a 0*a 6)) (a 0*a 4) (a 0^2*a 10) at e
  rw [x,y,r] at e
  exact ⟨hu,hv,e⟩

structure CommonRows (w : ℕ → K) (z : Fin 16 → K) (g : K) : Prop where
  a : z 0=0
  b : z 1=0
  d : z 2=0
  e : z 3=0
  p : g*z 4+2*w 4=0
  q : g*z 5+2*w 10=0
  r : g*z 7+z 6=0

theorem common_rows (h : Chart s t u v c w z) {g : K} (hg : g*c=1) :
    CommonRows w z g := by
  have unit (j : Fin 16) : factorAt s t u v j≠0 :=
    mul_ne_zero (pow_ne_zero _ h.left) (pow_ne_zero _ h.right)
  have j : sizeAt s t u v≠0 := mul_ne_zero (pow_ne_zero _ h.left) (pow_ne_zero _ h.right)
  let D := sizeAt s t u v
  have a : D*z 4+2*c*(D*w 4)=0 := h.eqs.ten
  have b : D^2*z 5+2*c*(D^2*w 10)=0 := by
    have f (i : Fin 16) (e : ∀ m, cut m i=2*level m) :
        factorAt s t u v i=D^2 := by
      rw [factorAt,e s,e t,Nat.mul_comm 2,Nat.mul_comm 2,pow_mul,pow_mul,←mul_pow]
      rfl
    have r := h.eqs.nine
    rw [f 5 (by intro m;cases m <;> decide)] at r
    exact r
  have m : factorAt s t u v 6=factorAt s t u v 7 := rfl
  refine ⟨(mul_eq_zero.mp h.eqs.row0).resolve_left (unit _),
    (mul_eq_zero.mp h.eqs.row1).resolve_left (unit _),
    (mul_eq_zero.mp h.eqs.row2).resolve_left (unit _),
    (mul_eq_zero.mp h.eqs.row3).resolve_left (unit _),?_,?_,?_⟩
  · apply mul_left_cancel₀ (show D≠0 from j)
    linear_combination g*a-2*D*w 4*hg
  · apply mul_left_cancel₀ (pow_ne_zero 2 (show D≠0 from j))
    linear_combination g*b-2*D^2*w 10*hg
  have k := h.eqs.six
  rw [m] at k
  apply mul_left_cancel₀ (unit 7)
  linear_combination g*k-factorAt s t u v 7*z 6*hg

#print axioms normalized
#print axioms common_rows
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.PolarLayer.Weighted

/-! All unbounded products cancel in the minors before any reduction. The remaining exponents are nonnegative on both bands. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.PolarLayer.Weighted
open MF25.ReflectionSixthPacket Source.Calc RatJet
open MultiplicationBudget.BReflection.TransferBase64
noncomputable section
set_option maxHeartbeats 4600000
set_option maxRecDepth 48000
variable {K : Type} [Field K]
    {u v c g : K} {w : ℕ → K} {z : Fin 16 → K}

theorem outer_rows (h : Chart .outer .outer u 1 c w z) (hg : g*c=1) :
    g*z 8+w 6*z 12=0 ∧ g*z 11+w 6*z 15=0 ∧ z 8*z 15-z 11*z 12=0 := by
  have a : u^3*1^3*z 8+c*(u^1*1^1*w 6)*(u^2*1^2*z 12)=0 := h.eqs.p11
  have b : u^2*1^2*z 11+c*(u^1*1^1*w 6)*(u^1*1^1*z 15)=0 := h.eqs.p3
  have e : z 8+c*w 6*z 12=0 := by
    apply mul_left_cancel₀ (pow_ne_zero 3 h.left)
    linear_combination a
  have f : z 11+c*w 6*z 15=0 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 h.left)
    linear_combination b
  refine ⟨?_,?_,?_⟩
  · linear_combination g*e-w 6*z 12*hg
  · linear_combination g*f-w 6*z 15*hg
  linear_combination z 15*e-z 12*f

theorem pair_zero {k l b : K} (a : k+b*l=0) {m n : K} (c : m+b*n=0) :
    k*n-m*l=0 := by linear_combination n*a-l*c

theorem higher_rows (h : Chart .meeting .outer u v c w z) :
    u^4*z 8*z 13-z 9*z 12=0 ∧ u^4*z 11*z 13-z 9*z 15=0 := by
  let b := c*(sizeAt .meeting .outer u v*w 6)
  have p : u^4*v^4*z 9+b*(u^6*v^3*z 13)=0 := h.eqs.p7
  have q : u^6*v^3*z 8+b*(u^4*v^2*z 12)=0 := h.eqs.p11
  have r : u^4*v^2*z 11+b*(u^2*v*z 15)=0 := by
    simpa only [pow_one] using (show u^4*v^2*z 11+b*(u^2*v^1*z 15)=0 from h.eqs.p3)
  constructor
  · apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 8 h.left) (pow_ne_zero 6 h.right))
    linear_combination pair_zero q p
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 6 h.left) (pow_ne_zero 5 h.right))
  linear_combination pair_zero r p

theorem lower_rows (h : Chart .inner .meeting u v c w z) :
    v^4*z 8*z 13-z 9*z 12=0 ∧ v^4*z 10*z 13-z 9*z 14=0 ∧
    u^6*v^4*z 11*z 13-z 9*z 15=0 := by
  let b := c*(sizeAt .inner .meeting u v*w 6)
  have p : u^4*v^4*z 9+b*(u^6*v^6*z 13)=0 := h.eqs.p7
  have q : u^6*v^6*z 8+b*(u^8*v^4*z 12)=0 := h.eqs.p11
  have r : u^6*v^6*z 10+b*(u^8*v^4*z 14)=0 := h.eqs.p5
  have j : u^8*v^4*z 11+b*(u^4*v^2*z 15)=0 := h.eqs.p3
  refine ⟨?_,?_,?_⟩
  · apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 12 h.left) (pow_ne_zero 8 h.right))
    linear_combination pair_zero q p
  · apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 12 h.left) (pow_ne_zero 8 h.right))
    linear_combination pair_zero r p
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 8 h.left) (pow_ne_zero 6 h.right))
  linear_combination pair_zero j p

#print axioms outer_rows
#print axioms higher_rows
#print axioms lower_rows
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.PolarLayer.Weighted

/-! Pass the common equations and the three decisive minors back to the original residue field. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.PolarLayer.Weighted
open MF25.ReflectionSixthPacket Source.Calc RatJet
open MultiplicationBudget.BReflection.TransferBase64
noncomputable section
set_option maxHeartbeats 4600000
set_option maxRecDepth 48000
variable {A K F : Type} [CommRing A] [Field K] [Field F] [CharZero F]
    (ι : A →+* K) (ψ : A →+* F)
    {u v g : A} {w : ℕ → A} {z : Fin 16 → A} {c : K}

structure Reduction (ι : A →+* K) (ψ : A →+* F) (w : ℕ → A) (c : K) (g : A) : Prop where
  faithful : Function.Injective ι
  start : w 0=1
  inverse : ι g*c=1
  small : ψ g=0

variable (h : Reduction ι ψ w c g)
include h

theorem reduce_base {s t : Side}
    (fit : Chart s t (ι u) (ι v) c (ι ∘ w) (ι ∘ z)) : Base (ψ ∘ w) (ψ ∘ z) := by
  obtain ⟨a,b,d,e,p,q,r⟩ := common_rows fit h.inverse
  have ca : z 0=0 := h.faithful (a.trans (map_zero ι).symm)
  have cb : z 1=0 := h.faithful (b.trans (map_zero ι).symm)
  have cd : z 2=0 := h.faithful (d.trans (map_zero ι).symm)
  have ce : z 3=0 := h.faithful (e.trans (map_zero ι).symm)
  have s' : g*z 4+2*w 4=0 := by
    apply h.faithful
    rw [map_add,map_mul,map_mul,map_ofNat,map_zero]
    exact p
  have t' : g*z 5+2*w 10=0 := by
    apply h.faithful
    rw [map_add,map_mul,map_mul,map_ofNat,map_zero]
    exact q
  have r' : g*z 7+z 6=0 := by
    apply h.faithful
    rw [map_add,map_mul,map_zero]
    exact r
  have i := congrArg ψ s'
  have j := congrArg ψ t'
  have k := congrArg ψ r'
  simp only [map_add,map_mul,map_ofNat,map_zero,h.small,zero_mul,zero_add] at i j k
  exact ⟨(congrArg ψ h.start).trans (map_one ψ),(congrArg ψ ca).trans (map_zero ψ),
    (congrArg ψ cb).trans (map_zero ψ),(congrArg ψ cd).trans (map_zero ψ),
    (congrArg ψ ce).trans (map_zero ψ),(mul_eq_zero.mp i).resolve_left (by norm_num),
    (mul_eq_zero.mp j).resolve_left (by norm_num),k⟩

theorem reduce_outer (fit : Chart .outer .outer (ι u) (ι 1) c (ι ∘ w) (ι ∘ z)) :
    Outer (ψ ∘ w) (ψ ∘ z) := by
  have a := reduce_base ι ψ h fit
  rw [map_one] at fit
  obtain ⟨i,j,k⟩ := outer_rows fit h.inverse
  have p : g*z 8+w 6*z 12=0 := by
    apply h.faithful
    rw [map_add,map_mul,map_mul,map_zero];exact i
  have q : g*z 11+w 6*z 15=0 := by
    apply h.faithful
    rw [map_add,map_mul,map_mul,map_zero];exact j
  have r : z 8*z 15-z 11*z 12=0 := by
    apply h.faithful
    rw [map_sub,map_mul,map_mul,map_zero];exact k
  refine ⟨a,?_,?_,?_⟩
  · simpa only [Function.comp_apply,map_add,map_mul,h.small,map_zero,zero_mul,zero_add] using congrArg ψ p
  · simpa only [Function.comp_apply,map_add,map_mul,h.small,map_zero,zero_mul,zero_add] using congrArg ψ q
  simpa only [Function.comp_apply,map_sub,map_mul,map_zero] using congrArg ψ r

omit [CharZero F] in
theorem reduce_higher (hu : ψ u=0)
    (fit : Chart .meeting .outer (ι u) (ι v) c (ι ∘ w) (ι ∘ z))
    (nz : ψ (z 9)≠0) : ψ (z 12)=0 ∧ ψ (z 15)=0 := by
  obtain ⟨a,b⟩ := higher_rows fit
  have p : u^4*z 8*z 13-z 9*z 12=0 := by
    apply h.faithful
    simp only [map_sub,map_mul,map_zero,map_pow]
    exact a
  have q : u^4*z 11*z 13-z 9*z 15=0 := by
    apply h.faithful
    simp only [map_sub,map_mul,map_zero,map_pow]
    exact b
  have i := congrArg ψ p
  have j := congrArg ψ q
  simp only [map_sub,map_mul,map_pow,map_zero,hu,zero_pow (by decide : (4:ℕ)≠0),
    zero_mul,zero_sub,neg_eq_zero] at i j
  exact ⟨(mul_eq_zero.mp i).resolve_left nz,(mul_eq_zero.mp j).resolve_left nz⟩

omit [CharZero F] in
theorem reduce_lower (hu : ψ u=0)
    (fit : Chart .inner .meeting (ι u) (ι v) c (ι ∘ w) (ι ∘ z)) (nz : ψ (z 9)≠0) :
    ψ (z 15)=0 ∧ ψ v^4*ψ (z 8)*ψ (z 13)-ψ (z 9)*ψ (z 12)=0 ∧
    ψ v^4*ψ (z 10)*ψ (z 13)-ψ (z 9)*ψ (z 14)=0 := by
  obtain ⟨a,b,d⟩ := lower_rows fit
  have p : v^4*z 8*z 13-z 9*z 12=0 := by
    apply h.faithful
    simp only [map_sub,map_mul,map_zero,map_pow]
    exact a
  have q : v^4*z 10*z 13-z 9*z 14=0 := by
    apply h.faithful
    simp only [map_sub,map_mul,map_zero,map_pow]
    exact b
  have r : u^6*v^4*z 11*z 13-z 9*z 15=0 := by
    apply h.faithful
    simp only [map_sub,map_mul,map_zero,map_pow]
    exact d
  have i := congrArg ψ r
  simp only [map_sub,map_mul,map_pow,map_zero,hu,zero_pow (by decide : (6:ℕ)≠0),
    zero_mul,zero_sub,neg_eq_zero] at i
  refine ⟨(mul_eq_zero.mp i).resolve_left nz,?_,?_⟩
  · simpa only [map_sub,map_mul,map_pow,map_zero] using congrArg ψ p
  simpa only [map_sub,map_mul,map_pow,map_zero] using congrArg ψ q

#print axioms reduce_base
#print axioms reduce_outer
#print axioms reduce_higher
#print axioms reduce_lower
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.PolarLayer.Weighted
