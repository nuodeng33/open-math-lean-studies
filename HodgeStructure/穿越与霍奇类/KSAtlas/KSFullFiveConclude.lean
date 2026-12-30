import KSFullFiveMultiply

namespace KSFive
open KSLane KSPorts
open scoped Matrix Manifold ContDiff
noncomputable section

variable {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

theorem cancelStart (D : A →+ A) (E : Bool → C →+ C) (b : Bool)
    (f : Bool → A →+ B) (g : Bool → Bool → B →+ C)
    (h : ∀ j, KSLane.null D (E j) ((g j false).comp (f false) - (g j true).comp (f true))) :
    KSLane.null D (both E) (((sign b).comp (table g)).comp (pair (f false) (-(f true)))) := by
  have r : KSLane.null D (both E) ((table g).comp (pair (f false) (-(f true)))) := by
    rw [startPass]
    exact pairNull _ _ (h false) (h true)
  exact pushed (KSPorts.same D).law (signChain b E) r

theorem cancelEnd (D : Bool → A →+ A) (E : C →+ C) (b : Bool)
    (f : Bool → Bool → A →+ B) (g : Bool → B →+ C)
    (h : ∀ i, KSLane.null (D i) E ((g false).comp (f false i) - (g true).comp (f true i))) :
    KSLane.null (both D) E ((line (g false) (-(g true))).comp ((table f).comp (sign (!b)))) := by
  have r : KSLane.null (both D) E ((line (g false) (-(g true))).comp (table f)) := by
    rw [endPass]
    exact lineNull _ _ (h false) (h true)
  exact pushed (u:=(line (g false) (-(g true))).comp (table f))
    (signChain (!b) D) (KSPorts.same E).law r

theorem cancelMiddle (D : Bool → A →+ A) (E : Bool → C →+ C) (b : Bool)
    (f : Bool → Bool → A →+ B) (g : Bool → Bool → B →+ C)
    (h : ∀ j i, KSLane.null (D i) (E j) ((g j false).comp (f false i) - (g j true).comp (f true i))) :
    KSLane.null (both D) (both E) (((table g).comp (sign (!b))).comp ((sign b).comp (table f))) := by
  rw [middlePass]
  exact tableNull _ _ h

end
end KSFive