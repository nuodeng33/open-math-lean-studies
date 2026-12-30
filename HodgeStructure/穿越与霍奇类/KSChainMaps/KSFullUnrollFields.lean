import KSFullUnrollNerve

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

variable (T : Lift U) (S : Lift W) (Q : Lift Z) (m : Γ) (z : V) (n : ℕ) (s : Word)

theorem recovered (P : ProductRule U.data W.data Z.data)
    (b : Bool) (x : Arrow (pair U.data b)) (y : Arrow (pair W.data (!b))) :
    read Q m z (P.multiply b x y) n s =
      spread (Q.U (m,0) z)
        (choose b (mask n (weave (KSCell.asFunction P) (stream x m z s)
          (fun p => stream y m z (advance p s))))) := by
  rw [←chooseMask]
  cases b
  · change read Q m z (((P.packed false true).full x y).row) n s = _
    erw [unrolled Q]
    apply congrArg (fun X => spread (Q.U (m,0) z) (mask n X))
    funext i j
    exact openSlot m z P x y s i j
  change read Q m z (((P.packed true false).full x y).swap.row) n s = _
  erw [unrolled Q]
  apply congrArg (fun X => spread (Q.U (m,0) z) (mask n X))
  funext i j
  change (twist i j ((P.packed true false).entry x y j i s) m).val z = _
  rw [KSCell.twistEval,openSlot]
  rfl

variable {b : Bool} {x : Arrow (pair U.data b)} {y : Arrow (pair W.data (!b))}
   {F : Word → Box A} {G : Word → Box B}

theorem transferred (P : ProductRule U.data W.data Z.data)
    (k : ∀ a d, Q.U (m,0) z (P.value a d) = P.value (T.U (m,0) z a) (S.U (m,0) z d))
    (r : carries T m z x F) (t : carries S m z y G) :
    read Q m z (P.multiply b x y) n s =
      choose b (mask n (weave (KSCell.asFunction P) (F s)
        (fun p => G (advance p s)))) := by
  rw [recovered,KSPush.spreadChosen,KSPush.spreadMasked]
  apply congrArg (fun X => choose b (mask n X))
  funext i j
  change Q.U (m,0) z (twist i j (P.value (stream x m z s i)
    (stream y m z (advance (horizontal i) s) j))) =
    twist i j (P.value (F s i) (G (advance (horizontal i) s) j))
  rw [r,t]
  unfold twist
  split
  · exact k _ _
  rw [map_neg,k]

end
end KSUnroll