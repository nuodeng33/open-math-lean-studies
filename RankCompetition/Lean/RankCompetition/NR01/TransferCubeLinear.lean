module

public import RankCompetition.NR01.TransferCubeJoin

/-! Both half vectors can be arbitrary signed linear images
of a lower-dimensional configuration. Only the values at the
selected points are required to be nonnegative. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Module
open scoped Classical

namespace RankCompetition.NR01.Transfer
open SpanCuts

variable {n r : ℕ} {I : Type*} [Fintype I]

def pairMap (A B : (I → ℝ) →ₗ[ℝ] (Fin r → ℝ)) :
    (I → ℝ) →ₗ[ℝ] (Fin r ⊕ Fin r → ℝ) where
  toFun z := Sum.elim (A z) (B z)
  map_add' x y := by ext i;cases i <;> simp
  map_smul' c x := by ext i;cases i <;> simp

lemma together_le {F G : Fin n → Fin r → ℝ}
    (X : Fin n → I → ℝ) (A B : (I → ℝ) →ₗ[ℝ] (Fin r → ℝ))
    (ha : ∀ i, F i = A (X i)) (hb : ∀ i, G i = B (X i)) :
    together F G ≤ dim X univ := by
  have he : SpanCuts.hull (joined F G) univ =
      (SpanCuts.hull X univ).map (pairMap A B) := by
    have hh : joined F G = pairMap A B ∘ X := by
      funext i
      rw [joined,ha,hb]
      rfl
    rw [hh,SpanCuts.hull,SpanCuts.hull,Submodule.map_span,Set.image_image]
    rfl
  unfold together dim
  rw [he]
  exact Submodule.finrank_map_le _ _

theorem Hollow.linear {F G : Fin n → Fin r → ℝ}
    (h : Hollow F G) (hn : 3 ≤ n) (X : Fin n → I → ℝ)
    (A B : (I → ℝ) →ₗ[ℝ] (Fin r → ℝ))
    (ha : ∀ i, F i = A (X i)) (hb : ∀ i, G i = B (X i))
    (hd : 2 * dim X univ ≤ r + 3) : prediction n ≤ r :=
  h.lower hn ((Nat.mul_le_mul_left _ (together_le X A B ha hb)).trans hd)

end RankCompetition.NR01.Transfer
