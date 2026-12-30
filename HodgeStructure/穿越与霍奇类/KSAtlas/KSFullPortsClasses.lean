import KSFullPortsIso

namespace KSPorts
open KSLane KSRecode
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V Γ)
open KSSeed (Period)
open KSSingle (move)
open KSBlock (oneD defaultD)
open KSArrow (slotAt)
variable {A B M N : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup M] [AddCommGroup N]

variable {D : A →+ A} {E : B →+ B} {L : M →+ M} {K : N →+ N}
    {f : A →+ B} {r : B →+ A} {g : M →+ N} {q : N →+ M}
    {u v h : B →+ M}

theorem shifted (a : chain D E f) (b : chain L K g)
    (c : between E L u v h) :
    between D K (across f g u) (across f g v) (across f g h) := by
  intro x
  change K (g (h (f x))) + g (h (f (D x))) = g (u (f x)) - g (v (f x))
  rw [b _,←a _,←map_add,c _,map_sub]

theorem pushed (a : chain D E f) (b : chain L K g) (c : KSLane.null E L u) :
    KSLane.null D K (across f g u) := by
  obtain ⟨H,hH⟩ := c
  refine ⟨across f g H,fun x => ?_⟩
  change g (u (f x)) = K (g (H (f x))) + g (H (f (D x)))
  rw [hH,b _,←a _,map_add]

theorem witness (a : Admissible D E f r) (b : Admissible L K g q) (c : ¬ KSLane.null E L u) :
    ¬ KSLane.null D K (across f g u) := by
  intro e
  have y := pushed a.reverse.law b.reverse.law e
  have t : across r q (across f g u)=u := by
    apply AddMonoidHom.ext
    intro x
    change q (g (u (f (r x))))=u x
    rw [a.right,b.left]
  rw [t] at y
  exact c y

end
end KSPorts