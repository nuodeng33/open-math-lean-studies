import KSFullPushPaired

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

open KSDg (full)
variable (T : Lift U) (S : Lift W) (Q : Lift Z) (m : Γ) (z : V)
  {n : ℕ} (w : Cell n) {b : Bool}

theorem naturalApply (a : A) (d : A →ₗ[ℂ] B) :
    S.U (m,0) z (d a) = (T.hom S).U (m,0) z d (T.U (m,0) z a) := by
  change _ = S.U (m,0) z (d ((T.U (m,0) z).symm (T.U (m,0) z a)))
  rw [LinearEquiv.symm_apply_apply]

theorem naturalComp (a : A →ₗ[ℂ] B) (d : B →ₗ[ℂ] C) :
    (T.hom Q).U (m,0) z (d.comp a) =
      ((S.hom Q).U (m,0) z d).comp ((T.hom S).U (m,0) z a) := by
  apply LinearMap.ext
  intro t
  exact naturalApply S Q m z (a ((T.U (m,0) z).symm t)) d

theorem fromDouble {x : Arrow (pair U.data b)} {y : Arrow (pair (U.hom W).data (!b))}
    {F : Word → Box A} {G : Word → Box (A →ₗ[ℂ] B)}
    (r : carries T m z x F) (t : carries (T.hom S) m z y G) :
    sourceMap (R:=ℂ) (read S m z ((applyRule U W).multiply b x y) w) =
      full (KSDg.first (R:=ℂ) b) fromOne F G n (word w) := by
  rw [transferred T (T.hom S) S m z w (applyRule U W) (naturalApply T S m z) r t,KSDg.beginning]
  exact (beginMapDegree b (F (word w)) (fun p => G (advance p (word w))) n).symm

theorem viaAmbient {x : Arrow (pair (U.hom W).data b)}
    {y : Arrow (pair (W.hom Z).data (!b))}
    {F : Word → Box (A →ₗ[ℂ] B)} {G : Word → Box (B →ₗ[ℂ] C)}
    (r : carries (T.hom S) m z x F) (t : carries (S.hom Q) m z y G) :
    middleMap (choose b (read (T.hom Q) m z ((composeRule U W Z).multiply b x y) w)) =
      full fromOne intoOne F G n (word w) := by
  rw [transferred (T.hom S) (S.hom Q) (T.hom Q) m z w (composeRule U W Z) (naturalComp T S Q m z) r t,
    chooseTwice,KSDg.crossing]
  exact (middleDegree (F (word w)) (fun p => G (advance p (word w))) n).symm

theorem toDouble {x : Arrow (pair (U.hom W).data b)}
    {y : Arrow (pair (W.hom KSDeck.System.constant).data (!b))}
    {F : Word → Box (A →ₗ[ℂ] B)} {G : Word → Box (B →ₗ[ℂ] ℂ)}
    (r : carries (T.hom S) m z x F) (t : carries (S.hom Lift.constant) m z y G) :
    targetMap (read (T.hom Lift.constant) m z
      ((composeRule U W KSDeck.System.constant).multiply b x y) w) =
      full intoOne (KSDg.last b) F G n (word w) := by
  rw [transferred (T.hom S) (S.hom Lift.constant) (T.hom Lift.constant) m z w
    (composeRule U W KSDeck.System.constant) (naturalComp T S Lift.constant m z) r t,KSDg.ending]
  exact (endMapDegree b (F (word w)) (fun p => G (advance p (word w))) n).symm

end
end KSPush