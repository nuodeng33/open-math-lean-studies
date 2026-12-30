import KSFullPortsSingles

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

variable (s t r : Fin 6)
  (f : (Period →₀ KSBar.Group A) →+ KSBar.Group B)
  (g : KSBar.Group B →+ (Period → KSBar.Group M))
  (x : (Period →₀ KSBar.Group A) →+ KSBar.Group B)
  (y : KSBar.Group B →+ (Period → KSBar.Group M))

theorem crossing (a : (switch r s).comp x = f.comp (summed r s Period))
    (b : (expanded r t Period).comp y = g.comp (switch r t)) :
    (g.comp (switch s t)).comp f =
      across (summed s r Period) (expanded r t Period) (y.comp x) := by
  apply AddMonoidHom.ext
  intro v
  have e : switch r s (x (summed s r Period v)) = f v := by
    have q : summed r s Period (summed s r Period v)=v := DFunLike.congr_fun (sumBack r s) v
    have z := DFunLike.congr_fun a (summed s r Period v)
    rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,q] at z
    exact z
  change g (switch s t (f v)) = expanded r t Period (y (x (summed s r Period v)))
  rw [←e,show ∀ w : KSBar.Group B, switch s t (switch r s w)=switch r t w from
    fun w => DFunLike.congr_fun (swap r s t) w]
  exact (DFunLike.congr_fun b _).symm

theorem pass (a : (switch r s).comp x = f.comp (summed r s Period))
    (b : (expanded r t Period).comp y = g.comp (switch r t))
    (h : (Period →₀ KSBar.Group A) →+ (Period → KSBar.Group M))
    (e : y.comp x = h) :
    (g.comp (switch s t)).comp f =
      across (summed s r Period) (expanded r t Period) h := by
  rw [crossing s t r f g x y a b,e]

end
end KSPorts