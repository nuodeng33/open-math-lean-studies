module

public import RankCompetition.NR01.TransferFeedback

/-! Extend the absolute-value condition to arbitrary choices of
signs. On comparable sign patterns the height difference is exactly
half the squared distance of the output triples. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical InnerProductSpace

namespace RankCompetition.NR01.Transfer.Feedback

variable {r : ℕ}

def flip (A : Finset (Fin r)) (z : Fin r → ℝ) := fun i => if i ∈ A then z i else -(z i)

def Signed (R : Mirror r) (A : Finset (Fin r)) (z : Fin r → ℝ) (h u v : ℝ) :=
  R.map (pack z 1 0 0) = pack (flip A z) h u v

def LinearOut (R : Mirror r) (A : Finset (Fin r)) (h u v : ℝ) :=
  ∃ z, Signed R A z h u v

variable {R : Mirror r} {A B C : Finset (Fin r)} {z w : Fin r → ℝ} {h g u v a b : ℝ}

lemma Responds.signed (h₁ : Responds R z 1 h u v)
    (hs : ∀ i, (0 < z i → i ∈ A) ∧ (i ∈ A → 0 ≤ z i)) :
    Signed R A z h u v := by
  have he : flip A z = fun i => |z i| := by
    funext i
    unfold flip
    split
    · exact (abs_of_nonneg ((hs i).2 (by assumption))).symm
    exact (abs_of_nonpos (not_lt.mp (mt (hs i).1 (by assumption)))).symm
  rw [Signed,he]
  exact h₁

lemma Signed.radius (h₁ : Signed R A z h u v) : h^2 + u^2 + v^2 = 1 := by
  have he := R.map.inner_map_map (pack z 1 0 0) (pack z 1 0 0)
  rw [h₁,pack_inner,pack_inner] at he
  have hh (i : Fin r) : flip A z i * flip A z i = z i * z i := by
    unfold flip
    split <;> ring
  simp_rw [hh] at he
  linarith

lemma Signed.compare (h₁ : Signed R A z h u v) (h₂ : Signed R B w g a b) (hs : A ⊆ B) :
    (1+h)*(1-g) = u*a + v*b := by
  have he := R.map.inner_map_map (pack z 1 0 0) (pack w 1 0 0)
  have hf := R.map.inner_map_map (pack z 1 0 0) (R.map (pack w 1 0 0))
  rw [h₁,h₂,pack_inner,pack_inner] at he
  rw [R.twice,h₁,h₂,pack_inner,pack_inner] at hf
  have hz : ∑ i, (flip A z i + z i) * (flip B w i - w i) = 0 := by
    apply sum_eq_zero
    intro i _
    by_cases hi : i ∈ A
    · simp [flip,hs hi]
    simp [flip,hi]
  simp only [add_mul,mul_sub,sum_add_distrib,sum_sub_distrib] at hz
  linarith

lemma LinearOut.distance (h₁ : LinearOut R A h u v) (h₂ : LinearOut R B g a b) (hs : A ⊆ B) :
    (h-g)^2 + (u-a)^2 + (v-b)^2 = 2*(g-h) := by
  obtain ⟨z,hz⟩ := h₁
  obtain ⟨w,hw⟩ := h₂
  linarith only [hz.radius,hw.radius,hz.compare hw hs]

lemma LinearOut.height (h₁ : LinearOut R A h u v) (h₂ : LinearOut R B g a b) (hs : A ⊆ B) :
    h ≤ g := by
  have hh := h₁.distance h₂ hs
  have hh' : 0 ≤ (h-g)^2 + (u-a)^2 + (v-b)^2 := by positivity
  linarith

lemma LinearOut.same (h₁ : LinearOut R A h u v) (h₂ : LinearOut R B h a b) (hs : A ⊆ B) :
    u = a ∧ v = b := by
  have hh := h₁.distance h₂ hs
  simp only [sub_self,zero_pow (by decide : (2:ℕ) ≠ 0),zero_add,mul_zero] at hh
  obtain ⟨ha,hb⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp hh
  exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp ha),sub_eq_zero.mp (sq_eq_zero_iff.mp hb)⟩

lemma LinearOut.unique (h₁ : LinearOut R A h u v) (h₂ : LinearOut R A g a b) :
    h = g ∧ u = a ∧ v = b := by
  have he := le_antisymm (h₁.height h₂ (Subset.refl _)) (h₂.height h₁ (Subset.refl _))
  subst g
  exact ⟨rfl,h₁.same h₂ (Subset.refl _)⟩

lemma LinearOut.orthogonal {k c d : ℝ}
    (h₁ : LinearOut R A h u v) (h₂ : LinearOut R B g a b) (h₃ : LinearOut R C k c d)
    (hs : A ⊆ B) (ht : B ⊆ C) :
    (g-h)*(k-g) + (a-u)*(c-a) + (b-v)*(d-b) = 0 := by
  linarith only [h₁.distance h₂ hs,h₂.distance h₃ ht,h₁.distance h₃ (hs.trans ht)]

end RankCompetition.NR01.Transfer.Feedback
