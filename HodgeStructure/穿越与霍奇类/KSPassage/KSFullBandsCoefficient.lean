import KSFullRegularBox

namespace KSBands
open KSRegular KSKoszul
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V nice reg)
open KSGerm (goodAt)
variable {M N R : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] [AddCommGroup R] [Module ℂ R]
    {I J : Type} {p : V}

open KSUnary (Word)
open KSBar (atom)
variable {S : V → KSBar.Complex M} {T : V → KSBar.Complex N} {W : V → KSBar.Complex R}
    {K : ∀ z, KSModel.Tensor (S z) (T z) (W z)}

structure Stable (K : ∀ z, KSModel.Tensor (S z) (T z) (W z)) : Prop where
  parity : ∀ z, (S z).P = (S 0).P
  reads : ∀ z u, (K z).read u = (K 0).read u
  scales : ∀ (a : ℂ) u x, (K 0).read (a • u) x = a • (K 0).read u x

omit [Module ℂ M] in
theorem Stable.grade (h : Stable K) (p : ℕ) (z : V) :
    KSCap.grade (S z) p = KSCap.grade (S 0) p := by
  induction p with
  | zero => rfl
  | succ p e =>
    apply AddMonoidHom.ext
    intro x
    rw [KSCap.gradeSucc,KSCap.gradeSucc,e,h.parity]

def applyRight (G : R →+ (M →+ N)) (x : M) : R →+ N where
  toFun u := G u x
  map_zero' := by rw [map_zero]; rfl
  map_add' u v := by rw [map_add]; rfl

omit [Module ℂ M] in
theorem Stable.coefficient (h : Stable K) (d : ℕ) (x : M)
    {f : V → R} (u : FiniteAt p f) :
    FiniteAt p (fun z => (K z).read (f z) (KSCap.grade (S z) d x)) := by
  have a : (fun z => (K z).read (f z) (KSCap.grade (S z) d x)) =
      (fun z => applyRight (K 0).read (KSCap.grade (S 0) d x) (f z)) := by
    funext z
    rw [h.reads z,h.grade d z]
    rfl
  rw [a]
  exact applied u _ (fun a v => h.scales a v _)

end
end KSBands