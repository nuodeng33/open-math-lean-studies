import KSFullInflateOperator

namespace KSInflate
open KSUnary KSKoszul
open scoped Matrix Manifold ContDiff
noncomputable section

open KSPlane (Δ Lift grid Cell tag reindex jump nerve)
open KSDeck (Γ V Sec)
open KSSingle (coords)
variable {A : Type} [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
  {U : KSDeck.System A} (T : Lift U) (m : Γ) (z : V)

abbrev model (A : Type) [AddCommGroup A] [Module ℂ A] (z : V) :=
  KSShift.two A (coords false z) (coords true z)

theorem different (H : (grid A).Total) :
    KSModel.boundary (model A z) (read T m z H) =
      read T m z ((nerve U.data).cech.D H) := by
  funext p w
  have e (p : ℕ) (s : Word) :
      read T m z ((nerve U.data).cech.D H) p s =
        observe T m z p s ((grid A).vertical p (H p) + (nerve U.data).delta H p) := rfl
  rw [e,map_add,vertical]
  cases p with
  | zero =>
    rw [Nerve.delta,map_zero,add_zero]
    rfl
  | succ p =>
    rw [Nerve.delta,sign,faces]
    rfl

omit [FiniteDimensional ℂ A] [Module ℂ A] in
theorem switch (x : Both A) (i j : Fin 4) :
    wholeParity x i j = KSDg.neg (wt i + wt j) • x i j := by
  fin_cases i <;> fin_cases j <;> simp [wholeParity,parity,KSDg.neg,wt]

theorem parityAt {p i j d : ℕ} (h : p+(i+j)=d+2) :
    KSDg.neg (i+j) = KSDg.neg (d+p) := by
  have e := KSDg.offset (i+j) p
  rw [show i+j+2*p=d+p+2 by omega,KSDg.sum (d+p),show KSDg.neg 2=1 by decide,mul_one] at e
  exact e.symm

theorem grading {H : (grid A).Total} {d : ℕ} (h : (grid A).hom (d+2) H) :
    KSModel.respects (model A z) d (read T m z H) := by
  refine ⟨focus T m z H,?_⟩
  intro p w
  change wholeParity (observe T m z p w (H p)) = _
  funext i j
  rw [switch,Pi.smul_apply,Pi.smul_apply]
  by_cases e : p+(wt i + wt j)=d+2
  · rw [parityAt e]
    rfl
  have r : observe T m z p w (H p) i j = 0 := by
    erw [value,h p _ _ _ e,map_zero]
    exact map_zero _
  rw [r,smul_zero]
  change _ = _ • observe T m z p w (H p) i j
  rw [r,smul_zero]

theorem missing {H : (grid A).Total} {d : ℕ} (h : (grid A).hom d H) :
    read T m z H (d+1)=0 := by
  funext w
  rw [read,(grid A).vanished h _ (by omega),map_zero]
  rfl

end
end KSInflate