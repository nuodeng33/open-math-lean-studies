import KSFullInflateGrid

namespace KSInflate
open KSUnary KSKoszul
open scoped Matrix Manifold ContDiff
noncomputable section

open KSPlane (Δ Lift grid Cell tag reindex jump nerve)
open KSDeck (Γ V Sec)
open KSSingle (coords)
variable {A : Type} [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
  {U : KSDeck.System A} (T : Lift U) (m : Γ) (z : V)

def observe (p : ℕ) (s : Word) : (grid A).Row p →+ Both A where
  toFun x i j := T.U (m,0) z ((U.data.move (s 0).2 (x (place m p s) i j)).val z)
  map_zero' := by
    funext i j
    change T.U (m,0) z ((U.data.move (s 0).2 0).val z) = 0
    rw [map_zero]
    exact map_zero _
  map_add' x y := by
    funext i j
    change T.U (m,0) z ((U.data.move (s 0).2 (x (place m p s) i j+y (place m p s) i j)).val z) =
      T.U (m,0) z _ + T.U (m,0) z _
    erw [map_add]
    exact map_add _ _ _

def read (H : (grid A).Total) (p : ℕ) (s : Word) := observe T m z p s (H p)

theorem focus (H : (grid A).Total) (p : ℕ) : order p (read T m z H p) := by
  intro s t e
  funext i j
  let action := fun a : Δ => fun r : Γ × Cell p =>
    T.U (m,0) z ((U.data.move a.2 (H p r i j)).val z)
  change action (s 0) (place m p s) = action (t 0) (place m p t)
  rw [place,place,fixed p s t e,e 0 (Nat.zero_le _)]

theorem coface (p i : ℕ) (x : (grid A).Row p) (s : Word) :
    observe T m z (p+1) s ((nerve U.data).r p i x) =
      observe T m z p (omitAt i s) x := by
  funext j k
  let r := place m (p+1) s
  change T.U (m,0) z ((U.data.move (s 0).2
      (U.data.move (jump r i) (x (reindex r i) j k))).val z) = _
  erw [KSDeck.Data.successive,shift,moved]
  rfl

theorem alt (p i : ℕ) (x : (grid A).Row p) (s : Word) :
    observe T m z (p+1) s ((nerve U.data).alt p i x) =
      KSDg.neg i • observe T m z p (omitAt i s) x := by
  simp only [Nerve.alt,KSDg.neg,neg_one_pow_eq_ite,Nat.even_iff]
  split
  · rw [coface,one_smul]
  rw [AddMonoidHom.neg_apply,map_neg,coface,neg_one_smul]

theorem faces (p : ℕ) (x : (grid A).Row p) (s : Word) :
    observe T m z (p+1) s ((nerve U.data).horizontal p x) =
      delta p (fun w => observe T m z p w x) s := by
  rw [Nerve.horizontal,Nerve.applySlice,map_sum,delta]
  exact Finset.sum_congr rfl (fun i _ => alt _ _ _ _ _ _ _)

end
end KSInflate