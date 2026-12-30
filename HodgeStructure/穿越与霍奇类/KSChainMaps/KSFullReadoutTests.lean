import KSFullReadoutLeading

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

open KSShift (plain one two oneZero twoZero)
open KSSplice (firstMap lastMap cross)

def test (K : KSModel.Tensor B C (model A z)) :=
  B.d=0 ∧ C.d=0 ∧ ∀ x, K.read (bottom (bottom x))=0 → x=0

theorem normal (b : Bool) (h : KSDeck.plane z) : coords b z = 0 := by
  cases b
  · exact Prod.ext h.2.2.1 h.2.2.2
  exact Prod.ext h.1 h.2.1

omit [FiniteDimensional ℂ A] in
theorem sourceTest (h : KSDeck.plane z) : test z (firstMap z A) := by
  refine ⟨?_,rfl,?_⟩
  · change (two ℂ (coords false z) (coords true z)).d = 0
    rw [normal z _ h,normal z _ h,twoZero]
  intro x e
  have p : sourceMap (bottom (bottom x)) (deltaAt ℂ 0 0) = 0 :=
    DFunLike.congr_fun e (deltaAt ℂ 0 0)
  simpa [sourceLast,deltaAt] using p

omit [FiniteDimensional ℂ A] in
theorem targetTest (h : KSDeck.plane z) : test z (lastMap z A) := by
  refine ⟨rfl,?_,?_⟩
  · change (two ℂ (coords false z) (coords true z)).d = 0
    rw [normal z _ h,normal z _ h,twoZero]
  intro x e
  apply LinearMap.ext
  intro a
  have p : targetMap (bottom (bottom x)) a = 0 := DFunLike.congr_fun e a
  rw [targetLast] at p
  exact congrFun (congrFun p 3) 3

omit [FiniteDimensional ℂ A] in
theorem middleTest {D : Type} [AddCommGroup D] [Module ℂ D]
    (h : KSDeck.plane z) (b : Bool) : test z (cross (X:=A) (Y:=D) z b) := by
  refine ⟨?_,?_,?_⟩
  · change (one A (coords b z)).d = 0
    rw [normal z _ h,oneZero]
  · change (one D (coords (!b) z)).d = 0
    rw [normal z _ h,oneZero]
  intro x e
  rw [KSSplice.crossValue] at e
  have a : KSOperator.choose b (bottom (bottom x)) = bottom (bottom x) := by
    cases b
    · rfl
    funext i j
    fin_cases i <;> fin_cases j <;> simp [KSOperator.choose,invert,twist,horizontal,bottom]
  rw [a] at e
  apply LinearMap.ext
  intro y
  let v : Box A := ![y,0,0,0]
  have p : middleMap (bottom (bottom x)) v = 0 := DFunLike.congr_fun e v
  rw [middleLast] at p
  exact congrFun p 3

end
end KSReadout