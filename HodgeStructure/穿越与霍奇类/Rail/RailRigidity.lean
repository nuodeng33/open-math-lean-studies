import RailBlock

namespace QuiverTransport
open Module Finset
noncomputable section

variable {K I J : Type*} [Field K] {V : I → Type*}
  [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
  {E : I → I → Type*}
  {A : ∀ i j, E i j → (V i →ₗ[K] V j)}
  {B : ∀ i j, E i j → ((J → V i) →ₗ[K] (J → V j))}
  {S : ∀ i, Submodule K (J → V i)}
  {U : ∀ i, Submodule K (V i)}

variable {W : I → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)]
  {D : ∀ i j, E i j → (W i →ₗ[K] W j)}
  {T : ∀ i, V i →ₗ[K] W i} {Z : ∀ i, Submodule K (W i)}

variable [Fintype I] {w : I → ℝ}
variable [∀ i, FiniteDimensional K (V i)] [∀ i, FiniteDimensional K (W i)]

theorem conserve :
    score w (innerPart T U Z) + score w (outerPart T U Z) = score w U + score w Z := by
  unfold score
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [← mul_add,← mul_add,← Nat.cast_add,← Nat.cast_add]
  unfold innerPart outerPart
  rw [exchange_rank]

theorem match_optimal (hu : Best A w U) (hz : Best D w Z) (h : Square A D T U Z) :
    Best A w (innerPart T U Z) ∧ Best D w (outerPart T U Z) := by
  have hi := inner_closed hu.1 hz.1 h
  have ho := outer_closed hu.1 hz.1 h
  have hc := conserve (w := w) (T := T) (U := U) (Z := Z)
  constructor
  · exact ⟨hi,fun X hx => by linarith only [hu.2 _ hx,hz.2 _ ho,hc]⟩
  · exact ⟨ho,fun X hx => by linarith only [hz.2 _ hx,hu.2 _ hi,hc]⟩

theorem rigid_right (hu : Best A w U) (hz : Largest D w Z) (h : Square A D T U Z) :
    ∀ i, (U i).map (T i) ≤ Z i := by
  intro i
  exact le_sup_right.trans (hz.2 _ (match_optimal hu hz.1 h).2 i)

theorem rigid_left (hu : Smallest A w U) (hz : Best D w Z) (h : Square A D T U Z) :
    ∀ i, (U i).map (T i) ≤ Z i := by
  intro i
  exact Submodule.map_le_iff_le_comap.mpr ((hu.2 _ (match_optimal hu.1 hz h).1 i).trans
    inf_le_right)

theorem transported_square {L : Type*} [Fintype J] [Fintype L] [Nonempty L]
    {C : ∀ i j, E i j → ((L → W i) →ₗ[K] (L → W j))}
    {R : ∀ i, (J → V i) →ₗ[K] (L → W i)}
    (hB : Covers A B) (hC : Covers D C) (hu : Best A w U) (hz : Largest D w Z)
    {n : ℕ} (hd : ∀ i, finrank K (V i) ≤ n) (hd' : ∀ i, finrank K (W i) ≤ n)
    (h : Square B C R (expand J U) (expand L Z)) :
    ∀ i, (copies J (U i)).map (R i) ≤ copies L (Z i) :=
  rigid_right (best_up hB hd hu) (retain_max hC hd' hz) h

end
end QuiverTransport
