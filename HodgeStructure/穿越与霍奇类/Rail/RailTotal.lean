import RailPolytope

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

variable [Fintype I] {w : I → ℝ}

variable [Fintype J] [∀ i, FiniteDimensional K (V i)] {n : ℕ}

theorem recover_flag (h : Covers A B) (hd : ∀ i, finrank K (V i) ≤ n)
    (hs : Follows B S) :
    ∃ L : ℕ → ∀ i, Submodule K (V i), Antitone L ∧ (∀ k, Follows A (L k)) ∧
      (∀ i, ∑ k ∈ range (Fintype.card J * n.factorial), width (L k i) =
        n.factorial * width (S i)) ∧
      (∀ (w : I → ℝ), Best B w S → ∀ k < Fintype.card J * n.factorial, Best A w (L k)) := by
  refine ⟨sectionAt n S,nested hd,downward h hd hs,recover hd,?_⟩
  intro w hw k hk
  obtain ⟨U,hu⟩ := exists_best A w
  exact best_down h hd hu hw hk

/-- The edge changes may be independent.  The same flag tests all weights. -/
theorem transport_law [Nonempty J] [DecidableEq J]
    (A : ∀ i j, E i j → (V i →ₗ[K] V j))
    (P Q : ∀ i j, E i j → Matrix J J K)
    (h : ∀ i j a, Q i j a * P i j a = 1) (hd : ∀ i, finrank K (V i) ≤ n)
    (w : I → ℝ) :
    let B := fun i j a => blend (P i j a) (A i j a)
    convexHull ℝ (profiles B 1) = convexHull ℝ (profiles A (Fintype.card J)) ∧
    (∀ S, Follows B S → ∃ L : ℕ → ∀ i, Submodule K (V i),
      Antitone L ∧ (∀ k, Follows A (L k)) ∧
      (∀ i, ∑ k ∈ range (Fintype.card J * n.factorial), width (L k i) =
        n.factorial * width (S i)) ∧
      (∀ (v : I → ℝ), Best B v S → ∀ k < Fintype.card J * n.factorial, Best A v (L k))) ∧
    ∃ Y Z, Smallest A w Y ∧ Largest A w Z ∧
      Smallest B w (expand J Y) ∧ Largest B w (expand J Z) ∧
      score w (expand J Z) = (Fintype.card J : ℝ) * score w Z := by
  have hc := transport (A := A) P Q h
  obtain ⟨Y,hy⟩ := exists_smallest A w
  obtain ⟨Z,hz⟩ := exists_largest A w
  exact ⟨polytope hc hd,fun _ hs => recover_flag hc hd hs,
    Y,Z,hy,hz,retain_min hc hd hy,retain_max hc hd hz,expand_score J⟩

end
end QuiverTransport
