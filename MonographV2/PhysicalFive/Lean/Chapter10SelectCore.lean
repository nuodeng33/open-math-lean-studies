import UpperFive

/-! The lifted coordinates consist of the three physical parameters and the
two coefficients of the line at the double reciprocal mark. -/

namespace StructureCompetition.Physical45.CompensationRoots.Selection
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

open Filter Set Topology

structure Datum where
  a : ℝ
  l : ℝ
  e : ℝ
  h : ℝ
  s : ℝ

abbrev Triple := Fin 3 → ℝ
def Datum.param (p : Datum) : Triple := ![p.a,p.l,p.e]
def Datum.curve (p : Datum) (y : ℝ) := upperStraight p.a p.l p.e y
def Allowed (y v : ℝ) : Prop := v = 0 ∨ finiteTest y v⁻¹ = 0

structure Fits (p : Datum) (y : ℝ) (f : ℝ → ℝ) : Prop where
  value : ∀ v, Allowed y v → p.curve y v = p.h + v*p.s + v^2*f v
  slope : HasDerivAt (p.curve y) p.s 0

def center (y : ℝ) : Datum :=
  ⟨solalpha y, sollambda y, solell y, solH0 y, solH1 y⟩

theorem fit_of_certificate (p : Datum) {y : ℝ} (hy : y ∈ Ioo lo hi)
    (f q : ℝ → ℝ) (df : DifferentiableAt ℝ f 0) (dq : DifferentiableAt ℝ q 0)
    (cert : ∀ v, upperNumerator p.a p.l p.e v (y-tangentSlope y*v) -
          upperWhole v (y-tangentSlope y*v)*(p.h + v*p.s + v^2*f v) =
          (v^2*residual y v)*q v) :
    Fits p y f := by
  let D := fun v => upperWhole v (y-tangentSlope y*v)
  have hit (v : ℝ) (hd : D v ≠ 0) :
      D v*(p.curve y v - (p.h + v*p.s + v^2*f v)) = (v^2*residual y v)*q v := by
    have dh : upperDen v (y-tangentSlope y*v) ≠ 0 := by
      intro hz
      apply hd
      simp [D, upperWhole, hz]
    have dD : 1-4*v*(-1-(y-tangentSlope y*v)) ≠ 0 := by
      intro hz
      apply hd
      simp [D, upperWhole, hz]
    rw [mul_sub]
    unfold D Datum.curve upperStraight
    rw [upper_cleared _ _ _ _ _ dh dD]
    exact cert v
  constructor
  · intro v hv
    have d := upper_whole_guard hy hv
    have r := hit v d
    have z : v^2*residual y v = 0 := by
      rcases hv with h | h
      · simp [h]
      · rw [← (reciprocal_order_two hy).2, h, mul_zero]
    rw [z, zero_mul] at r
    exact sub_eq_zero.mp ((mul_eq_zero.mp r).resolve_left d)
  · have hd : D 0 ≠ 0 := upper_whole_guard hy (Or.inl rfl)
    have hD : DifferentiableAt ℝ D 0 := by
      unfold D upperWhole upperDen
      fun_prop
    have dr : DifferentiableAt ℝ (residual y) 0 := by unfold residual; fun_prop
    let g := fun v => f v + residual y v*q v / D v
    have dg : DifferentiableAt ℝ g 0 := df.add ((dr.mul dq).div hD hd)
    have he : p.curve y =ᶠ[𝓝 0] (fun v => p.h + v*p.s + v^2*g v) := by
      filter_upwards [hD.continuousAt.eventually_ne hd] with v hv
      have h := hit v hv
      unfold g
      have hh : p.curve y v - (p.h + v*p.s + v^2*f v) = (v^2*residual y v)*q v / D v :=
        (eq_div_iff hv).mpr (by rw [mul_comm]; exact h)
      rw [(sub_eq_iff_eq_add).mp hh]
      ring
    have da := ((hasDerivAt_const (0:ℝ) p.h).add ((hasDerivAt_id' 0).mul_const p.s)).add
      (((hasDerivAt_id' (0:ℝ)).pow 2).mul dg.hasDerivAt)
    simpa using da.congr_of_eventuallyEq he

theorem center_fits {y : ℝ} (hy : y ∈ Ioo lo hi) (hp : Phi y = 0) :
    Fits (center y) y (fun _ => 0) := by
  apply fit_of_certificate _ hy _ (solsecantQuot y)
  · fun_prop
  · unfold solsecantQuot; fun_prop
  · intro v
    simpa only [center, hp, zero_mul, mul_zero, add_zero] using upper_exact_identity y v

def shift (p q b : Datum) (t : ℝ) : Datum :=
  ⟨p.a + t*(q.a-b.a), p.l + t*(q.l-b.l), p.e + t*(q.e-b.e),
   p.h + t*(q.h-b.h), p.s + t*(q.s-b.s)⟩

private theorem component (p q b : Datum) (t x w u r : ℝ) :
    x*(shift p q b t).e + w*(1+7*(shift p q b t).l/3) +
        (shift p q b t).a*u + (shift p q b t).l*r =
    x*p.e + w*(1+7*p.l/3) + p.a*u + p.l*r +
    t*((x*q.e + w*(1+7*q.l/3) + q.a*u + q.l*r) -
       (x*b.e + w*(1+7*b.l/3) + b.a*u + b.l*r)) := by
  dsimp [shift]
  ring

theorem shift_curve (p q b : Datum) (t y v : ℝ) :
    (shift p q b t).curve y v =
      p.curve y v + t*(q.curve y v - b.curve y v) := by
  dsimp only [Datum.curve, upperStraight, upperAlong, upperConstant]
  exact component p q b t _ _ _ _

theorem Fits.shifted {p q b : Datum} {y : ℝ} {f g : ℝ → ℝ}
    (hp : Fits p y f) (hq : Fits q y g) (hb : Fits b y (fun _ => 0)) (t : ℝ) :
    Fits (shift p q b t) y (fun v => f v + t*g v) := by
  constructor
  · intro v hv
    rw [shift_curve, hp.value _ hv, hq.value _ hv, hb.value _ hv]
    dsimp [shift]
    ring
  · rw [show (shift p q b t).curve y =
        fun v => p.curve y v + t*(q.curve y v - b.curve y v) from
          funext (shift_curve p q b t y)]
    exact hp.slope.add ((hq.slope.sub hb.slope).const_mul t)

#print axioms fit_of_certificate
#print axioms Fits.shifted
end
end StructureCompetition.Physical45.CompensationRoots.Selection
