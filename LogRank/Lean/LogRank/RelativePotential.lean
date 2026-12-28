module

public import LogRank.RelativePrice

/-! For every joint update the decrease in the expected entry,
if positive, is charged to a drop of the same potential. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Saddle

open Finset Real
variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    {a b u v : ℝ} {w s t : I → ℝ} {F : Matrix X Y ℝ} {r n k h : ℕ}

open PolygonXC
variable {p : X → ℝ} {q : Y → ℝ} {c : ℝ}

variable {P : I → X → ℝ} {Q : I → Y → ℝ} {T : Potential X Y}

def reduction (F : Matrix X Y ℝ) (w : I → ℝ) (P : I → X → ℝ) (Q : I → Y → ℝ) :=
  max (pair F (mix w P) (mix w Q) - avg w (fun i => pair F (P i) (Q i))) 0

structure Relative (F : Matrix X Y ℝ) (n : ℕ) (T : Potential X Y) : Prop where
  bound : ∀ p q, Paths.Mass p → Paths.Mass q →
    |T p q| ≤ 2*pair F p q*(log n - log (pair F p q))
  pay : ∀ {I : Type} [Fintype I] (w : I → ℝ) (P : I → X → ℝ) (Q : I → Y → ℝ),
    Paths.Mass w → (∀ i, Paths.Mass (P i)) → (∀ i, Paths.Mass (Q i)) →
    reduction F w P Q ≤ avg w (fun i => T (P i) (mix w Q)) - avg w (fun i => T (mix w P) (Q i))

theorem Pieces.pay (E : Pieces F n) (hw : Paths.Mass w) (hp : ∀ i, Paths.Mass (P i))
    (hq : ∀ i, Paths.Mass (Q i)) :
    reduction F w P Q ≤ avg w (fun i => E.estimate (P i) (mix w Q)) -
      avg w (fun i => E.estimate (mix w P) (Q i)) := by
  let U := fun j i => avg (P i) (E.L j)
  let V := fun j i => avg (Q i) (E.R j)
  let D := fun j => avg w (U j)*avg w (V j) - avg w (fun i => U j i*V j i)
  have ht (j) := drop hw (fun i => (avg_range (hp i) (E.left j)).1)
    (fun i => (avg_range (hq i) (E.right j)).1)
  have he : reduction F w P Q = max (∑ j, D j) 0 := by
    simp only [reduction,E.mean,avg_of_mix,avg_sum,D,U,V,sum_sub_distrib]
  rw [he]
  apply (show max (∑ j, D j) 0 ≤ ∑ j, max (D j) 0 from
    max_le (sum_le_sum (fun _ _ => le_max_left _ _)) (sum_nonneg (fun _ _ => le_max_right _ _))).trans
  simp only [Pieces.estimate,avg_sum,avg_of_mix]
  rw [← sum_sub_distrib]
  exact sum_le_sum fun j _ => ht j

theorem relative [Nonempty X] (hf : ∀ x y, F x y ≤ 1) (hw : Width F n) :
    ∃ T, Relative F n T := by
  obtain ⟨E⟩ := pieces hf hw
  exact ⟨E.estimate,fun _ _ => E.entropy,fun {_} _ _ _ _ => E.pay⟩

end LogRank.Saddle
