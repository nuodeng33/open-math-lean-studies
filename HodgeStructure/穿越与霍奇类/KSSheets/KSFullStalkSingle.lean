import KSFullStalkArrows

namespace KSStalk
open Filter Topology KSUniform KSKoszul
open scoped Matrix Manifold ContDiff
noncomputable section

open KSPlane (Lift sector reset grid)
open KSDeck (V Γ Sec)
variable {A : Type} [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
  {U : KSDeck.System A} (T : Lift U)

open KSSeed (Period)
open KSUnary (Word Arrow)
open KSSheet (raw lift)
open KSSingle (system Lifted)
variable (b : Bool) {F : V → A} (x : Lifted b T F) (p : V)

def topOne (φ : A →ₗ[ℂ] ℂ) : R Period :=
  scalar p φ (fun m => lift T b m x.val.a)

def visible := ∃ φ, ¬∃ y : Box (R Period), D (singlePair p b) y = bottom (topOne T b x p φ)

theorem exactOne (φ : A →ₗ[ℂ] ℂ) :
    (∃ y : Box (R Period), D (singlePair p b) y = bottom (topOne T b x p φ)) ↔
    ∀ᶠ z in 𝓝 0, ∀ m ∈ labels (z+p) b, φ ((lift T b m x.val.a).val (z+p)) = 0 :=
  (((KSActive.singleExact p b).1 _ (restrictClosed _ _)).trans
    (KSActive.vanishesIff _ _ (regular p φ (fun m => lift T b m x.val.a))))

theorem topOneAt (m : Period) (q : m ∈ labels p b) :
    (lift T b m x.val.a).val p =
    T.U (KSSheet.axis b m) (KSSheet.clear b m p) (F (KSSheet.clear b m p)) := by
  rw [KSSheet.value,x.property _ ((lifting p b).mp q)]

theorem seen (h : ∀ z, F z ≠ 0) (k : Fin 6) :
    visible T b x p ↔ KSReframe.simple k b (KSDeck.planeMap k p) := by
  rw [←onto]
  constructor
  · rintro ⟨φ,q⟩
    by_contra t
    exact q (KSActive.away _ _ t _ (restrictClosed _ _))
  rintro ⟨m,u⟩
  have v : (lift T b m x.val.a).val p ≠ 0 := by
    rw [topOneAt T b x p m u]
    intro r
    exact h _ ((T.U _ _).injective (r.trans (map_zero _).symm))
  obtain ⟨φ,q⟩ := separator v
  refine ⟨φ,fun a => ?_⟩
  have z := ((exactOne T b x p φ).mp a).self_of_nhds
  apply q
  simpa using (z m (by simpa using u))

end
end KSStalk