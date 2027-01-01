import Mathlib.Tactic.NoncommRing

namespace Slot
variable {A : Type*} [Ring A]

/-- A one-sided orthogonality condition is enough for the self-dual cut. -/
theorem edge {e f : A} (he : e*e=e) (hf : f*f=f) (h : f*e=0) :
    ((1-e)*(1-f))*((1-e)*(1-f))=(1-e)*(1-f) := by
  calc
    _ = ((1-e)*(1-e))*((1-f)*(1-f)) + (1-e)*(f*e-e*f)*(1-f) := by
      noncomm_ring
    _ = (1-e)*(1-f) := by
      have l : (1-e)*(1-e)=1-e := by
        rw [sub_mul, one_mul,mul_sub,mul_one,he]
        noncomm_ring
      have r : (1-f)*(1-f)=1-f := by
        rw [sub_mul, one_mul,mul_sub,mul_one,hf]
        noncomm_ring
      have s : (1-e)*e=0 := by rw [sub_mul,one_mul,he,sub_self]
      rw [l,r,h,zero_sub,mul_neg,←mul_assoc (1-e) e f,s]
      simp

theorem geometric (x z : A) (m : ℕ) : ∃ y, y*x = 1-(1-z*x)^m := by
  induction m with
  | zero => exact ⟨0,by simp⟩
  | succ m ih =>
    obtain ⟨y,hy⟩ := ih
    refine ⟨z+(1-z*x)*y,?_⟩
    rw [add_mul,mul_assoc,hy,pow_succ']
    noncomm_ring

/-- Restricted inverse, with no nilpotence hypothesis in the large corner. -/
theorem transfer {p u v y : A} (hp : p*p=p) (hu : u*p=u) (hv : p*v=v)
    (hy : y*(1+u*v)=1) : (p-v*y*u)*(p+v*u) = p := by
  calc
    _ = p*p+(p*v)*u-v*y*(u*p)-v*(y*(u*v))*u := by noncomm_ring
    _ = p+v*u-v*(y*(1+u*v))*u := by
      rw [hp,hu,hv]
      noncomm_ring
    _ = p := by rw [hy];noncomm_ring

theorem retract {e f u v R T z : A} {m : ℕ}
    (he : e*e=e) (hf : f*f=f) (h : f*e=0)
    (hu : u*((1-e)*(1-f))=u) (hv : ((1-e)*(1-f))*v=v)
    (eq : T*R=(1-e)*(1-f)+v*u)
    (hn : (1-z*(1+u*v))^m=0) :
    ∃ L : A, L * R = (1-e)*(1-f) := by
  obtain ⟨y,hy⟩ := geometric (1+u*v) z m
  rw [hn,sub_zero] at hy
  exact ⟨((1-e)*(1-f)-v*y*u)*T, by
    rw [mul_assoc,eq]
    exact transfer (edge he hf h) hu hv hy⟩

end Slot
