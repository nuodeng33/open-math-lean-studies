import RibbonAll
import RibbonFixed
namespace KSRibbon
variable {R K : Type} [Ring R] [CommRing K] [Algebra K R] {u t : K}

theorem local_charts (D E : R) (z k : K) (h : D*D=0) (ht : u*t=1)
    (hE : D*E+E*D=lam z • (1:R)) (hv : k*lam z=1) :
    let P := k • (D*E)
    let X : R := source z
    let Y := target z P
    P*P=P ∧ lam z • P=D*E ∧
    regularized (D*E) P u t z u t ∧ regularized (D*E) P u t z t u ∧
    Split 1 (1-d₀ u t X) (d₁ u t X Y) (d₂ u t X Y) (d₀ u t X)
       (leftA P t z u) (rightA P t z u) (leftC P u t z t) (rightC P u t z t) ∧
    Split 1 (1-d₀ u t X) (d₁ u t X Y) (d₂ u t X Y) (d₀ u t X)
       (leftA P t z t) (rightA P t z t) (leftC P u t z u) (rightC P u t z u) ∧
    leftA P t z t * leftC P u t z t + rightA P t z t*rightC P u t z t =
      (1-P)+(t^2) • P ∧
    leftA P t z u * leftC P u t z u + rightA P t z u*rightC P u t z u =
      (1-P)+(u^2) • P := by
  dsimp only
  have ht' : t*u=1 := by rw [mul_comm,ht]
  obtain ⟨ip,vp⟩ := image D E z k h hE hv
  have hv₀ : k*z*(1-z)=1 := by rw [mul_assoc]; exact hv
  have hv₁ : k*(1-z)*z=1 := by rw [mul_right_comm]; exact hv₀
  exact ⟨ip,vp,clear_one ht vp hv₀,clear_two ht vp hv₁,coincide ip ht z ht,
    coincide ip ht z ht',transition ip ht z,opposite ip ht z⟩

end KSRibbon