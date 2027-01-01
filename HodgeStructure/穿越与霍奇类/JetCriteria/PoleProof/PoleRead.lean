import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Module.LinearMap.Defs

/-! The comparison uses a common support throughout all summands. -/
namespace PoleRead

variable {k X U V W T Y Z : Type*} [CommRing k]
  [AddCommGroup X] [Module k X] [AddCommGroup U] [Module k U]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [AddCommGroup T] [Module k T] [AddCommGroup Y] [Module k Y]
  [AddCommGroup Z] [Module k Z]

structure Proof (k X U V W T Y Z : Type*) [CommRing k]
  [AddCommGroup X] [Module k X] [AddCommGroup U] [Module k U]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [AddCommGroup T] [Module k T] [AddCommGroup Y] [Module k Y]
  [AddCommGroup Z] [Module k Z] where
  upper : X →ₗ[k] U
  attach : U →ₗ[k] V
  loss : V →ₗ[k] W
  notice : W →ₗ[k] T
  stage : V →ₗ[k] Y
  read : X →ₗ[k] Y
  forget : Y →ₗ[k] Z
  full : Function.Surjective upper
  sharp : Function.Injective notice
  bypass : ∀ v, loss v = 0 → ∃ u, attach u = v
  same : ∀ x, stage (attach (upper x)) = read x
  support : ∀ x, forget (read x) = 0

namespace Proof
variable (P : Proof k X U V W T Y Z)

theorem select (v : V) (h : P.notice (P.loss v) = 0) :
    ∃ x, P.attach (P.upper x) = v := by
  have hk := P.sharp (show P.notice (P.loss v) = P.notice 0 by rw [h,map_zero])
  obtain ⟨u,hu⟩ := P.bypass _ hk
  obtain ⟨x,hx⟩ := P.full u
  exact ⟨x,by rw [hx,hu]⟩

theorem support_of_cancel (v : V) (h : P.notice (P.loss v) = 0) :
    P.forget (P.stage v) = 0 := by
  obtain ⟨x,hx⟩ := P.select _ h
  rw [←hx,P.same,P.support]

theorem combine {ι : Type*} (t : Finset ι) (v : ι → V) (w : ι → T) (c : ι → k)
    (hw : ∀ i, P.notice (P.loss (v i)) = w i)
    (agree : ∑ i ∈ t, c i • w i = 0) :
    P.forget (∑ i ∈ t, c i • P.stage (v i)) = 0 := by
  have h : P.notice (P.loss (∑ i ∈ t, c i • v i)) = 0 := by
    simp only [map_sum,map_smul,hw,agree]
  have := P.support_of_cancel _ h
  simpa only [map_sum,map_smul] using this

end Proof
end PoleRead
