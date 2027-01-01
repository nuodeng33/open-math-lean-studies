import BannerPairs
namespace BannerFlip
open BannerPairs
variable {G I : Type*} [Group G] [DecidableEq I]

def change (a b i : I) := decide (i=a) ^^ decide (i=b)

structure Signs (G I : Type*) [Group G] extends Basis G I where
  bit : G → I → Bool
  compose : ∀ g h i, bit (g*h) i=(bit g (move h i) ^^ bit h i)
  unit : ∀ i, bit 1 i=false
  elliptic : G → Bool
  product : ∀ g h, elliptic (g*h)=(elliptic g ^^ elliptic h)
  neutral : elliptic 1=false

namespace Signs
variable (d : Signs G I)

def swaps (g : G) (a b : I) :=
   d.move g = 1 ∧ ∀ i, d.bit g i = change a b i

omit [DecidableEq I] in
theorem invariant (g u : G) : d.elliptic (u*g*u⁻¹)=d.elliptic g := by
  have h := d.product u u⁻¹
  rw [mul_inv_cancel, d.neutral] at h
  rw [d.product,d.product]
  revert h
  cases d.elliptic u <;> cases d.elliptic g <;> cases d.elliptic u⁻¹ <;> decide

theorem transport (g u : G) {a b : I} (h : d.swaps g a b) :
    d.swaps (u*g*u⁻¹) (d.move u a) (d.move u b) := by
  refine ⟨by rw [map_mul,map_mul,map_inv,h.1,mul_one,mul_inv_cancel],?_⟩
  intro i
  have z := d.compose u u⁻¹ i
  rw [mul_inv_cancel,d.unit] at z
  rw [d.compose,d.compose,h.1,Equiv.Perm.one_apply,h.2]
  have r : change a b (d.move u⁻¹ i) = change (d.move u a) (d.move u b) i := by
    rw [map_inv]
    have e : ∀ p, (d.move u)⁻¹ i = p ↔ i = d.move u p := fun _ => (d.move u).symm_apply_eq
    simp only [change,e]
  rw [r]
  revert z
  cases d.bit u (d.move u⁻¹ i) <;> cases d.bit u⁻¹ i <;> cases change (d.move u a) (d.move u b) i <;> decide

theorem lift (g : G) {a b : I} (h : d.swaps g a b) (hne : a≠b)
    {i j : I} (hij : i≠j) : ∃ r, d.swaps r i j ∧ d.elliptic r=d.elliptic g := by
  obtain ⟨u,r,s⟩ := d.toBasis.pullTwo hne hij
  have e := d.transport g u h
  rw [r,s] at e
  exact ⟨_,e,d.invariant g u⟩

theorem joint (g : G) {a b : I} (h : d.swaps g a b) (hne : a≠b)
    {i j k : I} (hik : i≠k) (hjk : j≠k) :
    ∃ r, d.swaps r i j ∧ d.elliptic r=false := by
  obtain ⟨x,xs,xe⟩ := d.lift g h hne hik
  obtain ⟨y,ys,ye⟩ := d.lift g h hne hjk
  refine ⟨x*y,⟨by rw [map_mul,xs.1,ys.1,mul_one],?_⟩,?_⟩
  · intro t
    rw [d.compose,ys.1,Equiv.Perm.one_apply,xs.2,ys.2]
    unfold change
    cases decide (t=i) <;> cases decide (t=j) <;> cases decide (t=k) <;> decide
  · rw [d.product,xe,ye]; cases d.elliptic g <;> decide

end Signs
end BannerFlip