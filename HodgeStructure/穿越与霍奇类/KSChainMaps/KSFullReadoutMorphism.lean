import KSFullReadoutTests

namespace KSReadout
open KSUnary KSKoszul
open scoped Matrix Manifold ContDiff
noncomputable section

open KSPlane (Δ Lift grid Cell tag reindex jump nerve)
open KSDeck (Γ V Sec)
open KSSingle (coords)
variable {A : Type} [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
  {U : KSDeck.System A} (T : Lift U) (m : Γ) (z : V)

variable {M N : Type} [AddCommGroup M] [AddCommGroup N]
    {B : KSBar.Complex M} {C : KSBar.Complex N}
open KSInflate (read model pair)

theorem commutes (K : KSModel.Tensor B C (model A z))
    {X : (grid A).Total} (h : (nerve U.data).cech.Cycle X)
    (x : KSBar.Group M) :
    C.D (pair T m z K X x) = pair T m z K X (B.D x) := by
  have u := KSInflate.grading T m z (d:=2) h.1
  have q : K.observe (read T m z X) 5=0 := by
    funext s
    rw [KSModel.Tensor.observe,KSInflate.missing T m z (d:=4) h.1,Pi.zero_apply,map_zero]
    rfl
  have a : KSSeries.diff B C 2 (K.observe (read T m z X))=0 := by
    rw [←K.chain u,KSInflate.different,h.2]
    funext p s
    change K.read (KSInflate.observe T m z p s 0) = 0
    rw [map_zero,map_zero]
  have g := KSSeries.represents B C 5 (K.converts u) q
  rw [a,KSSeries.totalZero,show KSDg.neg 2=1 by decide,one_smul,sub_eq_zero] at g
  exact DFunLike.congr_fun g x

variable {E : V → KSBar.Complex M} {G : V → KSBar.Complex N}
  (L : ∀ p, KSModel.Tensor (E p) (G p) (model A p))

def witnessed (X : (grid A).Total) :=
  (∀ m z x, (G z).D (pair T m z (L z) X x) = pair T m z (L z) X ((E z).D x)) ∧
  (∀ m z, KSDeck.plane z → ¬KSModel.null (E z) (G z) (pair T m z (L z) X))

theorem nontrivial {X : (grid A).Total} {F : V → A} (a : T.actual F X)
    (h : ∀ z, KSDeck.plane z → F z ≠ 0)
    (t : ∀ z, KSDeck.plane z → test z (L z)) : witnessed T L X := by
  refine ⟨fun m z => commutes T m z (L z) a.1,?_⟩
  intro m z k
  obtain ⟨u,v,e⟩ := t z k
  exact detects T m z a k (h z k) _ u v e

end
end KSReadout