import KSFullThetaHom
import Mathlib.GroupTheory.OrderOfElement

namespace KSSeed
open Complex
open scoped Matrix
noncomputable section

def representative (n : ℕ) (a b c d : ℤ) : Period :=
  (((n:ℤ)*a,(n:ℤ)*b),((n:ℤ)*c,(n:ℤ)*d))

/-- Holomorphic endomorphisms in descent coordinates, on any
subgroup of the period lattice. The partial analyticity assumption
is enough to exclude additional endomorphisms. -/
structure DescendedEnd (H : AddSubgroup Period) (g : ℂ → ℂ → R2) : Prop where
  du : ∀ v i j, Differentiable ℂ (fun u => g u v i j)
  dv : ∀ u i j, Differentiable ℂ (fun v => g u v i j)
  natural : ∀ a ∈ H, ∀ x : Pair,
    g (x+displacement a).1 (x+displacement a).2 * step a x = step a x * g x.1 x.2

theorem finiteSubgroup (H : AddSubgroup Period) [Finite (Period ⧸ H)] :
    ∃ n : ℕ, 0 < n ∧ ∀ a : Period, n • a ∈ H := by
  refine ⟨Nat.card (Period ⧸ H),Nat.card_pos,?_⟩
  intro a
  apply (QuotientAddGroup.eq_zero_iff _).mp
  rw [QuotientAddGroup.mk_nsmul]
  exact card_nsmul_eq_zero'

theorem restrict {H : AddSubgroup Period} {g : ℂ → ℂ → R2} (h : DescendedEnd H g)
    {n : ℕ} (p : ∀ a : Period, n • a ∈ H) : Hom n g := by
  have m (a b c d) : representative n a b c d ∈ H := by
    simpa [representative,nsmul_eq_mul] using p ((a,b),(c,d))
  refine ⟨h.du,h.dv,?_,?_,?_,?_⟩
  · intro u v
    have k := h.natural _ (m 1 0 0 0) (u,v)
    simpa [representative,displacement,stepReal] using k
  · intro u v
    have k := h.natural _ (m 0 0 1 0) (u,v)
    simpa [representative,displacement,stepReal] using k
  · intro u v
    have k := h.natural _ (m 0 1 0 0) (u,v)
    simpa [representative,displacement,stepU] using k
  intro u v
  have k := h.natural _ (m 0 0 0 1) (u,v)
  simpa [representative,displacement,stepV] using k

theorem simpleOnFiniteCover (H : AddSubgroup Period) [Finite (Period ⧸ H)] (g : ℂ → ℂ → R2)
    (h : DescendedEnd H g) : ∃ a : ℂ, ∀ u v, g u v = a • (1:R2) := by
  obtain ⟨n,hn,k⟩ := finiteSubgroup H
  exact ⟨g 0 0 0 0,(restrict h k).scalar hn⟩

theorem noFiniteSplitting (H : AddSubgroup Period) [Finite (Period ⧸ H)]
    (f : ℂ → ℂ → ℂ) (h : ∀ u, Differentiable ℂ (f u))
    (r : ∀ a ∈ H, ∀ x : Pair, step a x *ᵥ ![f x.1 x.2,1] =
       divide a x • ![f (x+displacement a).1 (x+displacement a).2,1]) :
    False := by
  obtain ⟨n,hn,k⟩ := finiteSubgroup H
  obtain ⟨u,t⟩ := nonzero
  apply t
  apply noLarge _ (f u) (h u) n hn
  · intro v
    have p := congrFun (r _ (k ((0,0),(1,0))) (u,v)).symm 0
    simpa [nsmul_eq_mul,stepReal,divide,phaseZero,displacement] using p
  intro v
  have p := congrFun (r _ (k ((0,0),(0,1))) (u,v)).symm 0
  simpa [nsmul_eq_mul,stepV,divide,phaseZero,displacement,alongV,Matrix.mulVec,dotProduct,
         Fin.sum_univ_two] using p

end
end KSSeed
