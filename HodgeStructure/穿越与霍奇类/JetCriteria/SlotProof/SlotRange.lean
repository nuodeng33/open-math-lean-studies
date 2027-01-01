import SlotInverse
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Algebra.Algebra.Subalgebra.Basic

namespace Slot

variable {K A B : Type*} [Field K] [Ring A] [Ring B] [Algebra K A] [Algebra K B]
    [FiniteDimensional K B] (φ : A →ₐ[K] B)

theorem capture (x : A) (w : B) (hw : w*φ x = 1) :
    ∃ z : A, φ z * φ x = 1 := by
  let a : φ.range := ⟨φ x,x,rfl⟩
  let L : φ.range →ₗ[K] φ.range := LinearMap.mulLeft K a
  have h : Function.Injective L := by
    intro u v e
    have he : φ x * (u:B) = φ x * (v:B) := congrArg Subtype.val e
    have eg := congrArg (fun b => w*b) he
    rw [←mul_assoc,←mul_assoc,hw,one_mul,one_mul] at eg
    exact Subtype.ext eg
  obtain ⟨b,hb⟩ := LinearMap.surjective_of_injective h 1
  have ee : φ x * (b:B) = 1 := congrArg Subtype.val hb
  have eq : w = (b:B) := by rw [←one_mul (b:B),←hw,mul_assoc,ee,mul_one]
  obtain ⟨z,hz⟩ := b.property
  change φ z = (b:B) at hz
  exact ⟨z,by rw [hz,←eq,hw]⟩

theorem capError (e u v z : A) (heu : e*u=u) (hve : v*e=v) :
    1-(1+e*(z-1)*e)*(1+u*v)=e*(1-z*(1+u*v))*e := by
  calc
   _ = e*(1-z*(1+u*v))*e - u*v + (e*u)*(v*e)
             + e*(1-z)*(e*u)*v - e*(1-z)*u*(v*e) := by
      noncomm_ring
   _ = _ := by rw [heu,hve];noncomm_ring

theorem exchange {u v w : B}
    (hw : w*(1+v*u)=1) : (1-u*w*v)*(1+u*v)=1 := by
  calc
    _ = 1+u*v-u*(w*(1+v*u))*v := by noncomm_ring
    _ = _ := by rw [hw];noncomm_ring

/-- Only the small corner e needs nilpotence of the homologically trivial
endomorphisms. In particular A itself need not be finite-dimensional. -/
theorem split {f g u v e R T : A}
    (hf : f*f=f) (hg : g*g=g) (h : g*f=0)
    (hu : u*((1-f)*(1-g))=u) (hv : ((1-f)*(1-g))*v=v)
    (heu : e*u=u) (hve : v*e=v)
    (eq : T*R=(1-f)*(1-g)+v*u)
    (nil : ∀ y : A, φ y = 0 → ∃ m : ℕ, (e*y*e)^m=0)
    (invertible : ∃ w : B, w*(1+φ v*φ u)=1) :
    ∃ L : A, L * R = (1-f)*(1-g) := by
  obtain ⟨w,hw⟩ := invertible
  obtain ⟨z,hz⟩ := capture φ (1+u*v) (1-φ u*w*φ v) (by
    rw [map_add,map_one,map_mul]
    exact exchange hw)
  obtain ⟨m,hm⟩ := nil (1-z*(1+u*v)) (by rw [map_sub,map_mul,map_one,hz,sub_self])
  apply retract (z:=1+e*(z-1)*e) (m:=m) hf hg h hu hv eq
  rw [capError _ _ _ _ heu hve,hm]

end Slot
