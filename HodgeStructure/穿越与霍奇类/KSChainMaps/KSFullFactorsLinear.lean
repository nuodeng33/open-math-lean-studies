import KSFullFrameCross

namespace KSFactors
open KSUnary KSKoszul KSOperator
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (Γ V)
open KSPlane (Δ Lift)
open KSSingle (coords)
open KSShift (one two plain)
open KSAction (compatible slide)
variable {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
  (z : V) (b : Bool) (a : Δ)

open KSFrame (atBox atBoth moved onOne onPlain onTwo)

variable (e : A ≃ₗ[ℂ] A) (d : B ≃ₗ[ℂ] B)

theorem into (u : Box (A →ₗ[ℂ] B)) (x : A) :
    atBox d (intoOne u x) = intoOne (atBox (LinearEquiv.arrowCongr e d) u) (e x) :=
  funext fun i => (moved e d (u i) x).symm

theorem out (u : Box (A →ₗ[ℂ] B)) (x : Box A) :
    d (fromOne u x) = fromOne (atBox (LinearEquiv.arrowCongr e d) u) (atBox e x) := by
  change d (fromOne u x) = fromOne (fun j => LinearEquiv.arrowCongr e d (u j)) (fun j => e (x j))
  simp [fromOne,revertRow,Fin.sum_univ_four]

theorem start (u : Box A) (x : Both ℂ) :
    atBox e (remove u x) = remove (atBox e u) x := by
  funext i
  change e (remove u x i) = remove (fun j => e (u j)) x i
  simp [remove,testRow,revertRow,parity,Fin.sum_univ_four,map_smul]

theorem finish (u : Box (A →ₗ[ℂ] ℂ)) (x : Box A) :
    adjoin u x = adjoin (atBox (LinearEquiv.arrowCongr e (LinearEquiv.refl ℂ ℂ)) u) (atBox e x) := by
  funext i j
  change adjoin u x i j =
    adjoin (fun k => LinearEquiv.arrowCongr e (LinearEquiv.refl ℂ ℂ) (u k)) (fun k => e (x k)) i j
  fin_cases i <;> simp [adjoin,parity]

theorem dropping (u : Box A) (x : Both ℂ) :
    atBox e (KSDg.first b u x) = KSDg.first b (atBox e u) x := by
  cases b
  · exact start e u x
  exact start e u (swapped (R:=ℂ) x)

theorem adjoining (u : Box (A →ₗ[ℂ] ℂ)) (x : Box A) :
    KSDg.last b u x = KSDg.last b
      (atBox (LinearEquiv.arrowCongr e (LinearEquiv.refl ℂ ℂ)) u) (atBox e x) := by
  cases b
  · exact congrArg (swapped (R:=ℂ)) (finish e u x)
  exact finish e u x

theorem preservation (n : ℕ) (u : Box A) :
    atBox e (sheet n u) = sheet n (atBox e u) := by
  funext i
  change e (if n=horizontal i then u i else 0) =
    if n=horizontal i then e (u i) else 0
  split
  · rfl
  exact map_zero _

end
end KSFactors