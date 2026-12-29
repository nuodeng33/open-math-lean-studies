import MotionExtra

noncomputable section
namespace PeriodMotion
open Matrix
variable {ι κ U F : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable [Field F] [CharZero F] [AddCommGroup U] [Module F U]
variable {J : Matrix ι ι F} {K : Matrix κ κ F} {T : Matrix κ ι F}
variable {B : U →ₗ[F] Matrix ι κ F} {g : U →ₗ[F] U →ₗ[F] F} {u : U}

open Module
variable {E : Type*} [AddCommGroup E] [Module F E] [FiniteDimensional F E]
variable {a : Matrix κ ι F →ₗ[F] E} {b : U →ₗ[F] E}
variable {m : E →ₗ[F] Matrix ι κ F × (U → Matrix κ κ F)}

omit [CharZero F] [DecidableEq ι] in
theorem factorRank {T₀ : Matrix Point Point F} (P : Matrix Point ι F) (h : P * J * Pᵀ = T₀)
    (hn : T₀.rank = Fintype.card ι) : J.rank = Fintype.card ι := by
  refine le_antisymm J.rank_le_card_width ?_
  rw [← hn, ← h]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

theorem withCentralForm {j : F} (hj : j*j = -1) (hJ : Jᵀ = -J)
    (P : Matrix Point ι F) (hp : P * J * Pᵀ = active j)
    (hn : Fintype.card ι = 512) (hn' : Fintype.card κ = 512)
    (ha : ∀ x, m (a x) = lhs J B x) (hb : ∀ u, m (b u) = rhs K B g u)
    (s : E →ₗ[F] F × F) (sa : ∀ x, s (a x) = 0) (sb : ∀ u, s (b u) = 0)
    {d z : E} (hd : (s d).1 ≠ 0) (hz : (s z).1 = 0) (hy : (s z).2 ≠ 0) :
    262146 ≤ finrank F E ∧
    (finrank F E = 262146 →
      ∃ t : U →ₗ[F] Matrix κ ι F, ∀ u, a (t u) = b u ∧ full J K B g u (t u)) := by
  have hr := factorRank P hp ((halfRank hj).trans hn.symm)
  have hc := twoReadings hJ ha hb s sa sb hd hz hy
  rw [hr,hn,hn'] at hc
  exact hc

end PeriodMotion
