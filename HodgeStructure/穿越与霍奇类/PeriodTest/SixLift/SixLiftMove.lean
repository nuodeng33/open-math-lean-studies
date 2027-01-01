import SixLiftPencil

namespace SixLift
variable {R ι : Type*} [CommRing R]

/-- The passive pair at j has entries B j and C j and a common weight. -/
def original (a₁ a₂ a₃ a₄ a₅ a₆ : R) (I : Finset ι) (B C : ι → R) : R :=
  a₁+a₂+a₃+a₄+a₅+a₆+∑ j ∈ I, (B j+C j)

def motion (a₁ a₂ a₃ a₄ a₅ a₆ l k x y z u : R)
    (I : Finset ι) (B C H : ι → R) : R :=
  (a₁+l*a₄)*x+(a₃+k*a₆)*y-(a₁+a₃+a₅)*z+(a₂-a₅)*u+∑ j ∈ I, (B j+C j)*H j

def moved (a₁ a₂ a₃ a₄ a₅ a₆ l k x y z u t q : R)
    (I : Finset ι) (B C H : ι → R) : R :=
  a₁*((t+(x-z))*q)+a₂*((t+u)*q)+a₃*((t+(y-z))*q)+
  a₄*((t+l*x)*q)+a₅*((t-(z+u))*q)+a₆*((t+k*y)*q) +
    ∑ j ∈ I, (B j*((t+H j)*q) + C j*((t+H j)*q))

def ratio (l k x y z u t q : R) (I : Finset ι) (H : ι → R) : R :=
  ((t+(x-z))*q)*((t+u)*q)*((t+(y-z))*q)*((t+l*x)*q)*((t-(z+u))*q)*((t+k*y)*q) *
    ∏ j ∈ I, (((t+H j)*q)*((t+H j)*q))

theorem pair_sum (t q : R) (I : Finset ι) (B C H : ι → R) :
    (∑ j ∈ I, (B j*((t+H j)*q) + C j*((t+H j)*q))) =
    t*q*(∑ j ∈ I, (B j+C j)) + q*(∑ j ∈ I, (B j+C j)*H j) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem moved_zero {a₁ a₂ a₃ a₄ a₅ a₆ l k x y z u : R}
    {I : Finset ι} {B C H : ι → R}
    (ha : original a₁ a₂ a₃ a₄ a₅ a₆ I B C = 0)
    (hm : motion a₁ a₂ a₃ a₄ a₅ a₆ l k x y z u I B C H = 0) (t q : R) :
    moved a₁ a₂ a₃ a₄ a₅ a₆ l k x y z u t q I B C H = 0 := by
  unfold moved
  rw [pair_sum]
  unfold original at ha
  unfold motion at hm
  linear_combination t*q*ha + q*hm

theorem ratio_eq (l k x y z u t q : R) (I : Finset ι) (H : ι → R) :
    ratio l k x y z u t q I H =
      six l k x y z u t * ((q^3) * ∏ j ∈ I, (t+H j)*q)^2 := by
  unfold ratio six
  rw [Finset.prod_mul_distrib]
  ring

theorem passage {a₁ a₂ a₃ a₄ a₅ a₆ s b g l k x y z u p φ : R}
    {I : Finset ι} {B C H : ι → R}
    (ha : original a₁ a₂ a₃ a₄ a₅ a₆ I B C = 0)
    (hm : motion a₁ a₂ a₃ a₄ a₅ a₆ l k x y z u I B C H = 0)
    (hb : IsUnit b) (hl : l*k = 1) (hu : p*u = z*x*y)
    (he : b = p-(z+u)*level l k x y z) (hg : b*g = level l k x y z)
    (hφ : φ*b = s^2*p) {r t q : R}
    (hv : (pencil s b g l k x y z u t).hit r = 0) (hq : t*q = 1) :
    (∀ d : R, (t+d)*q = 1+d*q) ∧
    moved a₁ a₂ a₃ a₄ a₅ a₆ l k x y z u t q I B C H = 0 ∧
    φ * ratio l k x y z u t q I H =
      ((pencil s b g l k x y z u t).value r * q^3 * ∏ j ∈ I,(t+H j)*q)^2 := by
  refine ⟨fun d => by rw [add_mul,hq], moved_zero ha hm t q, ?_⟩
  rw [ratio_eq, ← mul_assoc, ← pencil_root hb hl hu he hg hφ hv]
  ring

end SixLift
