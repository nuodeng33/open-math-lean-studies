import PolarJetThick
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Isomorphisms

namespace PolarJet

variable {K P U V R : Type*} [Field K] [AddCommGroup P] [AddCommGroup U]
    [AddCommGroup V] [AddCommGroup R] [Module K P] [Module K U] [Module K V] [Module K R]

theorem factor_dual (f : P →ₗ[K] U) (g : P →ₗ[K] R)
    (h : ∀ x, f x = 0 → g x = 0) :
    ∃ r : U →ₗ[K] R, ∀ x, r (f x) = g x := by
  have hh : f.ker ≤ g.ker := fun x hx => h x hx
  obtain ⟨r,hr⟩ := LinearMap.exists_extend
    ((f.ker.liftQ g hh).comp f.quotKerEquivRange.symm.toLinearMap)
  refine ⟨r,?_⟩
  intro x
  have a := DFunLike.congr_fun hr (⟨f x,x,rfl⟩ : f.range)
  change r (f x) = (f.ker.liftQ g hh)
    (f.quotKerEquivRange.symm ⟨f x,x,rfl⟩) at a
  exact a.trans (congrArg (f.ker.liftQ g hh)
    (f.quotKerEquivRange_symm_apply_image x (show f x ∈ f.range from ⟨x,rfl⟩)))

theorem thick_injection (T : Tower) (n : ℕ)
    (b : T.B n →+ U) (i : U →ₗ[K] V)
    (hz : ∀ z, b ((T.link n).restrictB z) = 0)
    (hk : ∀ x, i x = 0 → ∃ y, b y = x) :
    Function.Injective i := by
  intro x y h
  obtain ⟨z,hz'⟩ := hk (x-y) (by rw [map_sub,h,sub_self])
  exact sub_eq_zero.mp (hz'.symm.trans (no_edge T n b hz _))

theorem source_iff (T : Tower) (n : ℕ)
    (b : T.B n →+ U) (i : U →ₗ[K] V)
    (hz : ∀ z, b ((T.link n).restrictB z) = 0)
    (hk : ∀ x, i x = 0 → ∃ y, b y = x)
    (D : P →ₗ[K] U) (cycle : Set P) (hd : ∀ x, D x = 0 ↔ x ∈ cycle)
    (g : P →ₗ[K] R) :
    (∃ r : V →ₗ[K] R, ∀ x, r (i (D x)) = g x) ↔ ∀ x ∈ cycle, g x = 0 := by
  constructor
  · rintro ⟨r,h⟩ x hx
    rw [← h,(hd x).mpr hx,map_zero,map_zero]
  · intro h
    apply factor_dual (i.comp D) g
    intro x hx
    exact h x ((hd x).mp (thick_injection T n b i hz hk
      (show i (D x) = i 0 by rw [map_zero]; exact hx)))

end PolarJet
