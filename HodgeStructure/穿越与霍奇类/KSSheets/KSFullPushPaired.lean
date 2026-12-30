import KSFullPushView

namespace KSPush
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

variable (T : Lift U) (S : Lift W) (Q : Lift Z) (m : Γ) (z : V)
  {n : ℕ} (w : Cell n)
def spread (e : A ≃ₗ[ℂ] A) (X : Both A) : Both A := fun i j => e (X i j)

omit [FiniteDimensional ℂ A] in
theorem spreadChosen (e : A ≃ₗ[ℂ] A) (b : Bool) (X : Both A) :
    spread e (choose b X) = choose b (spread e X) := by
  cases b
  · rfl
  funext i j
  change e (twist i j (X j i)) = twist i j (e (X j i))
  unfold twist
  split
  · rfl
  exact map_neg e _

omit [FiniteDimensional ℂ A] in
theorem spreadMasked (e : A ≃ₗ[ℂ] A) (k : ℕ) (X : Both A) :
    spread e (mask k X) = mask k (spread e X) := by
  funext i j
  change e (if k = length i j then X i j else 0) =
    if k = length i j then e (X i j) else 0
  split
  · rfl
  exact map_zero e

variable {b : Bool} {x : Arrow (pair U.data b)} {y : Arrow (pair W.data (!b))}
   {F : Word → Box A} {G : Word → Box B}

theorem transferred (P : ProductRule U.data W.data Z.data)
    (k : ∀ a d, Q.U (m,0) z (P.value a d) = P.value (T.U (m,0) z a) (S.U (m,0) z d))
    (r : carries T m z x F) (t : carries S m z y G) :
    read Q m z (P.multiply b x y) w =
      choose b (mask n (weave (KSCell.asFunction P) (F (word w))
        (fun p => G (advance p (word w))))) := by
  rw [slots,KSCell.readout]
  change spread (Q.U (m,0) z) _ = _
  rw [spreadChosen,spreadMasked]
  apply congrArg (fun X => choose b (mask n X))
  funext i j
  change Q.U (m,0) z (twist i j (P.value (stream x m z (word w) i)
    (stream y m z (advance (horizontal i) (word w)) j))) =
    twist i j (P.value (F (word w) i) (G (advance (horizontal i) (word w)) j))
  rw [r,t]
  unfold twist
  split
  · exact k _ _
  rw [map_neg,k]

end
end KSPush