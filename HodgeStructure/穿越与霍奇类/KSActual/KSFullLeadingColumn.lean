import KSFullLeadingRead

namespace KSLeading
open KSKoszul KSUnary KSShift
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V Γ)
open KSSeed (Period)
open KSPlane (reset Lift)
open KSBlock (index residual)
open KSUniform (labels)
variable {X Y : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]

structure Bright (v : Word → Box X) : Prop where
  focus : ∀ i, order (horizontal i) (fun w => v w i)
  alive : v 0 3 ≠ 0

variable {v : Word → Box X}

omit [Module ℂ X] in
theorem ordered (a : Bright v) (n : ℕ) : order n (KSShift.columns v n) := by
  intro s t e
  funext i
  by_cases h : n=horizontal i
  · subst n
    simp only [KSShift.columns,KSOperator.sheet,ite_true]
    exact a.focus i s t e
  simp [KSShift.columns,KSOperator.sheet,h]

theorem transferred (u : X →ₗ[ℂ] Y) (e : Function.Injective u) (a : Bright v) :
    Bright (fun w i => u (v w i)) :=
  ⟨fun i s t h => congrArg u (a.focus i s t h),
    fun h => a.alive (e (h.trans (map_zero u).symm))⟩

variable [FiniteDimensional ℂ X] {U : KSDeck.System X}
    (T : Lift U) (b : Bool) {f : V → X} (x : KSSingle.Lifted b T f)
    (k : Fin 6) (z : V) (j : Period)

theorem bright (h : j ∈ labels z b) (r : ∀ p, f p≠0) : Bright (sample T b x k z j) := by
  refine ⟨depends T b x k z j,?_⟩
  rw [top T b x k z j h]
  intro u
  exact r _ ((T.U _ _).injective (u.trans (map_zero _).symm))

end
end KSLeading