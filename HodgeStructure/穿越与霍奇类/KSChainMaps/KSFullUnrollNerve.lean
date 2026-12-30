import KSFullInflateHomotopy

namespace KSUnroll
open KSUnary KSOperator KSKoszul
open scoped Matrix Manifold ContDiff
noncomputable section

open KSPlane (grid Lift Cell sector)
open KSDeck (V Γ)
open KSDg (stream)
variable {A B C : Type}
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [AddCommGroup C] [Module ℂ C] [FiniteDimensional ℂ C]
    {U : KSDeck.System A} {W : KSDeck.System B} {Z : KSDeck.System C}
open KSPush (spread carries)
open KSInflate (read place cell)

variable (T : Lift U) (m : Γ) (z : V)

theorem centered (Q : Cochain U.data KSDeck.f KSDeck.g) (n : ℕ)
    (s : Word) (i j : Fin 4) :
    U.data.move (s 0).2 (Q.row n (place m n s) i j) =
      if n=length i j then Q.atSlot i j s m else 0 := by
  change U.data.move (s 0).2
    (if n=length i j then Q.atSlot i j (word (cell n s)) (m+(s 0).1) else 0) = _
  by_cases h : n=length i j
  · subst n
    have a := Q.focus i j _ _ (KSInflate.inWord (length i j) s)
    rw [Q.equivariance] at a
    rw [ite_eq_left rfl,ite_eq_left rfl]
    exact congrFun a _
  rw [ite_eq_right h,ite_eq_right h,map_zero]

theorem unrolled (Q : Cochain U.data KSDeck.f KSDeck.g) (n : ℕ)
    (s : Word) :
    read T m z Q.row n s =
      spread (T.U (m,0) z)
        (mask n (fun i j => (Q.atSlot i j s m).val z)) := by
  funext i j
  erw [KSInflate.read,KSInflate.value,centered]
  change _ = T.U _ _ (if n=length i j then (Q.atSlot i j s m).val z else 0)
  split <;> rfl

theorem openSlot {b c : Bool} (P : ProductRule U.data W.data Z.data)
    (x : Arrow (pair U.data b)) (y : Arrow (pair W.data c)) (s : Word) (i j : Fin 4) :
    (((P.packed b c).entry x y i j s) m).val z =
      weave (KSCell.asFunction P) (stream x m z s)
        (fun p => stream y m z (advance p s)) i j := by
  rw [Coupling.entry,KSCell.twistEval]
  rfl

end
end KSUnroll