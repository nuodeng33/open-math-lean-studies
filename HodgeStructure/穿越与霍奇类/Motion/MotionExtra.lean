import MotionActive

noncomputable section
namespace PeriodMotion
open Matrix
variable {ι κ U F : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable [Field F] [NeZero (2:F)] [AddCommGroup U] [Module F U]
variable {J : Matrix ι ι F} {K : Matrix κ κ F} {T : Matrix κ ι F}
variable {B : U →ₗ[F] Matrix ι κ F} {g : U →ₗ[F] U →ₗ[F] F} {u : U}

open Module
variable {E : Type*} [AddCommGroup E] [Module F E] [FiniteDimensional F E]
variable {a : Matrix κ ι F →ₗ[F] E} {b : U →ₗ[F] E}
variable {m : E →ₗ[F] Matrix ι κ F × (U → Matrix κ κ F)}

omit [NeZero (2:F)] [FiniteDimensional F E] in
theorem probes (s : E →ₗ[F] F × F) {d z : E} (hd : (s d).1 ≠ 0)
    (hz : (s z).1 = 0) (hy : (s z).2 ≠ 0) :
    Function.Surjective s := by
  rintro ⟨x,y⟩
  let c := x / (s d).1
  let r := (y-c*(s d).2) / (s z).2
  refine ⟨c • d + r • z,?_⟩
  rw [map_add,map_smul,map_smul]
  apply Prod.ext
  · simp [c,hz,div_mul_cancel₀ _ hd]
  · simp [r,div_mul_cancel₀ _ hy]

theorem twoReadings (hJ : Jᵀ = -J)
    (ha : ∀ x, m (a x) = lhs J B x) (hb : ∀ u, m (b u) = rhs K B g u)
    (s : E →ₗ[F] F × F) (sa : ∀ x, s (a x) = 0) (sb : ∀ u, s (b u) = 0)
    {d z : E} (hd : (s d).1 ≠ 0) (hz : (s z).1 = 0) (hy : (s z).2 ≠ 0) :
    Fintype.card κ * J.rank + 2 ≤ finrank F E ∧
    (finrank F E = Fintype.card κ * J.rank + 2 →
      ∃ t : U →ₗ[F] Matrix κ ι F, ∀ u, a (t u) = b u ∧ full J K B g u (t u)) := by
  have he := compressed hJ ha hb s sa sb
  have h : finrank F (LinearMap.range s) = 2 := by
    rw [LinearMap.range_eq_top.mpr (probes s hd hz hy),finrank_top,finrank_prod]
    simp
  rwa [h] at he

end PeriodMotion
