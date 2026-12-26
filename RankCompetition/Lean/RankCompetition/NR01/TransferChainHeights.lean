module

public import RankCompetition.NR01.TransferSignField

/-! Along an increasing chain, the heights can strictly increase at
most three times. We work in the plane with a determinant identity. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.NR01.Transfer.Feedback

variable {r : ℕ} {R : Mirror r} {A B C : Finset (Fin r)}
  {x y z : Fin r → ℝ} {h g k u v a b c d : ℝ}

lemma LinearOut.level_bounds (h₁ : LinearOut R A h u v) : -1 ≤ h ∧ h ≤ 1 := by
  have he := h₁.choose_spec.radius
  constructor <;> nlinarith [sq_nonneg u,sq_nonneg v]

lemma Signed.determinant (h₁ : Signed R A x h u v) (h₂ : Signed R B y g a b) (hs : A ⊆ B) :
    (u*b - v*a)^2 = 2*(1+h)*(1-g)*(g-h) := by
  have he := h₁.compare h₂ hs
  have hf : (u*b - v*a)^2 =
      (u^2+v^2)*(a^2+b^2) - (u*a+v*b)^2 := by ring
  rw [hf,← he,show u^2+v^2 = 1-h^2 by linarith only [h₁.radius],
    show a^2+b^2 = 1-g^2 by linarith only [h₂.radius]]
  ring

lemma Signed.transverse (h₁ : Signed R A x h u v) (h₂ : Signed R B y g a b)
    (hs : A ⊆ B) (ha : -1 < h) (hb : g < 1) (ht : h < g) : u*b - v*a ≠ 0 := by
  intro e
  have he := h₁.determinant h₂ hs
  have hp : 0 < 2*(1+h)*(1-g)*(g-h) :=
    mul_pos (mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith)) (by linarith)
  rw [e] at he
  linarith

lemma Signed.rectangle (h₁ : Signed R A x h u v) (h₂ : Signed R B y g a b)
    (h₃ : Signed R C z k c d) (hs : A ⊆ B) (ht : B ⊆ C) :
    (u*b - v*a)*(a*d - b*c) = 0 := by
  have he : (u*b - v*a)*(a*d - b*c) =
      (u*a + v*b)*(a*c + b*d) - (u*c + v*d)*(a^2+b^2) := by ring
  rw [he,← h₁.compare h₂ hs,← h₂.compare h₃ ht,← h₁.compare h₃ (hs.trans ht),
    show a^2+b^2 = 1-g^2 by linarith only [h₂.radius]]
  ring

lemma LinearOut.chain (h₁ : LinearOut R A h u v) (h₂ : LinearOut R B g a b)
    (h₃ : LinearOut R C k c d) (hs : A ⊆ B) (ht : B ⊆ C)
    (h₀ : h < g) (hg : g < k) : h = -1 ∨ k = 1 := by
  by_contra! he
  have ha := h₁.level_bounds.1.lt_of_ne (Ne.symm he.1)
  have hb := h₃.level_bounds.2.lt_of_ne he.2
  obtain ⟨x,hx⟩ := h₁
  obtain ⟨y,hy⟩ := h₂
  obtain ⟨z,hz⟩ := h₃
  exact mul_ne_zero (hx.transverse hy hs ha (hg.trans hb) h₀)
    (hy.transverse hz ht (ha.trans h₀) hb hg) (hx.rectangle hy hz hs ht)

theorem LinearOut.length {D E : Finset (Fin r)} {l f i m j o : ℝ}
    (h₁ : LinearOut R A h u v) (h₂ : LinearOut R B g a b) (h₃ : LinearOut R C k c d)
    (h₄ : LinearOut R D l f i) (h₅ : LinearOut R E m j o)
    (hs : A ⊆ B) (ht : B ⊆ C) (hu : C ⊆ D) (hv : D ⊆ E) :
    h = g ∨ g = k ∨ k = l ∨ l = m := by
  by_contra! he
  have h₀ := h₁.level_bounds
  have ha := h₅.level_bounds
  have h₂' := h₁.height h₂ hs
  have h₄' := h₄.height h₅ hv
  have hq := h₂.chain h₃ h₄ ht hu
    ((h₂.height h₃ ht).lt_of_ne he.2.1) ((h₃.height h₄ hu).lt_of_ne he.2.2.1)
  have h₁' := h₂'.lt_of_ne he.1
  have h₅' := h₄'.lt_of_ne he.2.2.2
  rcases hq with hq|hq <;> linarith

end RankCompetition.NR01.Transfer.Feedback
