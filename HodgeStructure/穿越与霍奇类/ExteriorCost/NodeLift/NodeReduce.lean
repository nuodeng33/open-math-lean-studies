import NodeSing

open Matrix
namespace NodeLift
variable {R ι A B : Type*} [CommRing R] [CommRing A] [CommRing B]
  [DecidableEq ι] [Fintype ι]

theorem map_diag (q : R →+* A) (z : R) :
    q.mapMatrix (z • (1 : Matrix ι ι R)) = q z • (1 : Matrix ι ι A) := by
  ext i j
  by_cases h : i=j <;> simp [h]

theorem reduce_row (q : R →+* A) (π : R →+* B) (e g : R)
    (cancel : ∀ a : R, q (e*a) = 0 → π a = 0)
    (X Y : Matrix ι ι R) (h : q (X.det + e*g) = 0)
    (ha : q.mapMatrix (X.adjugate + e • Y) = 0) :
    (π.mapMatrix X) * (π.mapMatrix Y) = π g • (1 : Matrix ι ι B) := by
  rw [←map_mul,←map_diag,←sub_eq_zero,←map_sub]
  apply scale_cancel q π e cancel
  rw [row_identity,map_sub,map_mul,ha,mul_zero,map_diag,h,zero_smul,sub_zero]

theorem force_pow (X Y : Matrix ι ι B) (h : X.det = 0)
    (z : B) (h1 : X * Y = z • (1 : Matrix ι ι B)) :
    z ^ Fintype.card ι = 0 := by
  have a := congrArg Matrix.det h1
  rw [det_mul,h,zero_mul,det_smul,det_one,mul_one] at a
  exact a.symm

theorem eliminate [IsReduced B] (q : R →+* A) (π : R →+* B)
    (e g : R) (he : e*e=0) (cancel : ∀ a : R, q (e*a) = 0 → π a = 0)
    (X Y : Matrix ι ι R) (h : q (X.det + e*g) = 0)
    (ha : q.mapMatrix (X.adjugate + e • Y) = 0) :
    π g = 0 := by
  have hz : (π.mapMatrix X).det = 0 := by
    rw [← RingHom.map_det]
    exact reduce_det q π e g _ he cancel h
  have a := reduce_row q π e g cancel X Y h ha
  exact IsReduced.eq_zero _ ⟨_,force_pow _ _ hz _ a⟩

end NodeLift
