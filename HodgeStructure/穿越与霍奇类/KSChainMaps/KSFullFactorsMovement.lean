import KSFullFactorsLinear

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

open KSPlane (sector Lift)
open KSShift (columns)
variable [FiniteDimensional ℂ A] [FiniteDimensional ℂ B]
    {U : KSDeck.System A} {W : KSDeck.System B} (T : Lift U) (S : Lift W)
    (m : Γ)

def carried (L : Γ → V → Word → Box A) :=
  ∃ x : Arrow (pair U.data b), ∀ t y, KSPush.carries T t y x (L t y)

theorem moves {L : Γ → V → Word → Box A} (h : carried b T L) (s : Word) :
    atBox (T.U a (sector m z)) (L m z (addAll a s)) =
      L (m+a.1) (KSDeck.shift a.2 z) s := by
  obtain ⟨x,h⟩ := h
  funext i
  change T.U a (sector m z) (L m z _ i) = _
  rw [h,h,T.relate]
  change T.U _ _ (U.U a.2 z ((x.letter i (addAll a s) m).val z)) =
    T.U _ _ ((x.letter i s (m+a.1)).val (KSDeck.shift a.2 z))
  rw [x.equivariance]
  exact congrArg _ (LinearEquiv.apply_symm_apply _ _)

theorem movesAt {L : Γ → V → Word → Box A} (h : carried b T L)
    (p : ℕ) (s : Word) :
    atBox (T.U a (sector m z)) (columns (L m z) p (addAll a s)) =
      columns (L (m+a.1) (KSDeck.shift a.2 z)) p s := by
  rw [KSShift.columns,preservation,moves z b a T m h]
  rfl

theorem focus {L : Γ → V → Word → Box A} (h : carried b T L) (p : ℕ) :
    order p (columns (L m z) p) := by
  obtain ⟨x,h⟩ := h
  intro s t e
  funext i
  by_cases k : p=horizontal i
  · subst p
    have u := congrArg (KSShift.atPoint m z) (x.focus i s t e)
    simp only [KSShift.columns,sheet,ite_true]
    rw [h m z s i,h m z t i]
    exact congrArg (T.U (m,0) z) u
  simp [KSShift.columns,sheet,k]

theorem converted {L : Γ → V → Word → Box A}
    {F : V → A} {x : KSArrow.Realization U b F}
    (h : ∀ t y, KSPush.carries T t y x.val (L t y))
    (G : KSTurn.Map U W) (u : ∀ t y v, G.lin (T.U t y v) = S.U t y (G.lin v)) :
    carried b S (fun t y => KSPush.convert G (L t y)) :=
  ⟨(G.reverse x).val,fun t y => KSPush.reverse T S t y (x:=x) G (u _ _) (h t y)⟩

end
end KSFactors