import KSFullInflateView

namespace KSInflate
open KSUnary KSKoszul
open scoped Matrix Manifold ContDiff
noncomputable section

open KSPlane (Δ Lift grid Cell tag reindex jump nerve)
open KSDeck (Γ V Sec)
open KSSingle (coords)
variable {A : Type} [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
  {U : KSDeck.System A} (T : Lift U) (m : Γ) (z : V)

theorem value (s : Word) (p : ℕ) (x : (grid A).Row p) (i j : Fin 4) :
    observe T m z p s x i j =
      T.U (m,0) z ((U.data.move (s 0).2 (x (place m p s) i j)).val z) := rfl

theorem sign (p : ℕ) (x : (grid A).Row p) (s : Word) :
    observe T m z p s (Atlas.sign x) = wholeParity (observe T m z p s x) := by
  funext i j
  rw [value]
  have h : wholeParity (observe T m z p s x) i j =
      if (wt i + wt j)%2=0 then observe T m z p s x i j else -observe T m z p s x i j := by
    fin_cases i <;> fin_cases j <;> simp [wholeParity,parity,wt]
  rw [h,value]
  unfold Atlas.sign
  split
  · rfl
  erw [map_neg]
  exact map_neg _ _

omit [FiniteDimensional ℂ A] in
theorem readVertical (H : Both (Sec A)) :
    (fun i j => T.U (m,0) z ((product KSDeck.f KSDeck.g H i j).val z)) =
      product (coords false z) (coords true z) (fun i j => T.U (m,0) z ((H i j).val z)) := by
  have v (i : KSDeck.I) (u : Sec A) :
      (KSDeck.X i • u : Sec A).val z = z i • u.val z := rfl
  have o : (0:Sec A).val z = 0 := rfl
  have a (x y : Sec A) : (x+y).val z = x.val z + y.val z := rfl
  have q (x y : Sec A) : (x-y).val z = x.val z - y.val z := rfl
  have n (x : Sec A) : (-x).val z = -x.val z := rfl
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [product,D,Matrix.vecHead,Matrix.vecTail,KSDeck.f,KSDeck.g,coords,
      KSUnary.first,KSUnary.second,o,a,q,n,v,map_smul]

theorem vertical (p : ℕ) (x : (grid A).Row p) (s : Word) :
    observe T m z p s ((grid A).vertical p x) =
      product (coords false z) (coords true z) (observe T m z p s x) := by
  have h := readVertical T m z (U.data.lifted (s 0).2 (x (place m p s)))
  erw [KSDeck.Data.vertical] at h
  exact h

end
end KSInflate