import ParityChartC2Inverse

/-! # Joint Lipschitz inverse family from the same physical transverse branch. -/
noncomputable section
namespace MAIS.CoinLine.ParityChart
open MeasureTheory Set Real Filter Finset
open scoped Topology ENNReal RealInnerProductSpace
open MAIS.CoinLine MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed
variable {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [PseudoMetricSpace P]

theorem box_inverse_family {f : P → E → E} {S : Set P} {B : Set E} (hB : IsCompact B)
    {lam : P → ℝ} {b : P → E} {eps δ C γ : ℝ}
    (hγ : 1 < γ) (hC : 0 ≤ C) (hLam : ∀ p ∈ S, 0 < lam p ∧ γ ≤ lam p-eps)
    (hv : ∀ p ∈ S, ∀ x ∈ B, ‖affineResidual (f p) (lam p) (b p) x‖ ≤ δ)
    (hL : ∀ p ∈ S, ∀ x ∈ B, ∀ y ∈ B,
      dist (affineResidual (f p) (lam p) (b p) x) (affineResidual (f p) (lam p) (b p) y) ≤ eps*dist x y)
    (hm : ∀ p ∈ S, ∀ y ∈ B, Metric.closedBall ((lam p)⁻¹ • (y-b p)) ((lam p)⁻¹*δ) ⊆ B)
    (hP : ∀ p ∈ S, ∀ p' ∈ S, ∀ x ∈ B, dist (f p x) (f p' x) ≤ C*dist p p') :
    ∃ inv : P → E → E,
      (∀ p ∈ S, ∀ y ∈ B, inv p y ∈ B ∧ f p (inv p y) = y) ∧
      (∀ p ∈ S, ∀ x ∈ B, f p x ∈ B → inv p (f p x) = x) ∧
      ∀ p ∈ S, ∀ p' ∈ S, ∀ y ∈ B, ∀ y' ∈ B,
        dist (inv p y) (inv p' y') ≤ (C/γ)*dist p p' + γ⁻¹*dist y y' := by
  classical
  have hγp : 0 < γ := zero_lt_one.trans hγ
  have h (p : P) (hp : p ∈ S) (y : E) (hy : y ∈ B) : ∃! x : E, x ∈ B ∧ f p x=y :=
    affine_inverse_compact hB hy (hLam p hp).1 (by linarith [(hLam p hp).2])
      (hv p hp) (hL p hp) (hm p hp y hy)
  let inv : P → E → E := fun p y => if hp : p ∈ S ∧ y ∈ B then
    Classical.choose (h p hp.1 y hp.2) else 0
  have hI (p : P) (hp : p ∈ S) (y : E) (hy : y ∈ B) :
      inv p y ∈ B ∧ f p (inv p y)=y := by
    dsimp only [inv]
    rw [dif_pos (And.intro hp hy)]
    exact (Classical.choose_spec (h p hp y hy)).1
  refine ⟨inv,hI,?_,?_⟩
  · intro p hp x hx hy
    dsimp only [inv]
    rw [dif_pos (And.intro hp hy)]
    exact ((Classical.choose_spec (h p hp (f p x) hy)).2 x ⟨hx,rfl⟩).symm
  · intro p hp p' hp' y hy y' hy'
    obtain ⟨hx,hex⟩ := hI p hp y hy
    obtain ⟨hx',hex'⟩ := hI p' hp' y' hy'
    have hdist := dist_triangle (f p (inv p y)) (f p' (inv p' y')) (f p (inv p' y'))
    have hb := (mul_le_mul_of_nonneg_right (hLam p hp).2 dist_nonneg).trans
      (affine_lower_lip (hLam p hp).1.le (hL p hp) hx hx')
    have hh := hb.trans hdist
    rw [hex,hex',dist_comm y'] at hh
    have hh' := hP p hp p' hp' (inv p' y') hx'
    rw [hex'] at hh'
    have ht : γ*dist (inv p y) (inv p' y') ≤ dist y y' + C*dist p p' := by linarith
    have hh'' : γ*((C/γ)*dist p p'+γ⁻¹*dist y y') = dist y y' + C*dist p p' := by
      field_simp [hγp.ne']
      <;> ring
    exact (mul_le_mul_left hγp).mp (hh''.symm ▸ ht)

#print axioms box_inverse_family


end MAIS.CoinLine.ParityChart
