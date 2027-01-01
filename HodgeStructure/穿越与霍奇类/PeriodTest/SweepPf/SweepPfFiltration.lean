import SweepPfAverage

/-! A cohomology class is represented by the signed ordered cups c σ.
The subspace B encodes the allowed coboundaries. The coefficient test
does not depend on T being finite. -/

noncomputable section
namespace SweepPf

variable {K T E : Type*} [Field K] [CharZero K] [AddCommGroup E] [Module K E]
  {k : ℕ} (U : Submodule K E) [Module.Finite K U] (Q : E →ₗ[K] E →ₗ[K] K)
  (degree : T → ℕ) (B : Submodule K (T → K)) (y : T → K)
  (c : Perms k → T → K)

theorem filtration
    (hcoeff : ∀ x, (fun σ => c σ x) ∈
      Submodule.span K (contributions U Q k (degree x)))
    (hc : ∀ σ, c σ - y ∈ B) :
    ∃ z : T → K, z - y ∈ B ∧
      ∀ x, degree x < 2 * k - Module.finrank K U → z x = 0 :=
  ⟨average c, mean_power B y c hc, average_low U Q degree c hcoeff⟩

theorem top_vanish
    (hcoeff : ∀ x, (fun σ => c σ x) ∈
      Submodule.span K (contributions U Q k (degree x)))
    (hc : ∀ σ, c σ - y ∈ B)
    (htop : ∀ x, degree x ≤ k)
    (hr : Module.finrank K U < k) : y ∈ B := by
  obtain ⟨z,hz,h⟩ := filtration U Q degree B y c hcoeff hc
  have zz : z = 0 := by
    funext x
    exact h x (by have := htop x; omega)
  simpa [zz] using hz

theorem rank_forced
    (hcoeff : ∀ x, (fun σ => c σ x) ∈
      Submodule.span K (contributions U Q k (degree x)))
    (hc : ∀ σ, c σ - y ∈ B)
    (htop : ∀ x, degree x ≤ k)
    (hn : y ∉ B) : k ≤ Module.finrank K U :=
  le_of_not_gt fun h => hn (top_vanish U Q degree B y c hcoeff hc htop h)

end SweepPf
