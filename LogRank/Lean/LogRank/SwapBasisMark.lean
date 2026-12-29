module

public import LogRank.SwapBasisBuild

/-! The two alphabets give exact opposite-color zeros in the same feature space. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.SwapBasis

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Real BlockTilt BlockQuad BlockComm ColumnCost
variable {s t l ρ : ℝ}

variable [Fintype I] [Fintype X] [Fintype Y] {f : X → Y → Bool}
 {a : X → I → ℝ} {B : Y → I → ℝ}

variable [Fintype U] {p z : X → U → ℝ} {x : X}

variable [Fintype J] {g : X → J → ℝ}

def Ready (a : X → I → ℝ) (g : X → J → ℝ) (x : X) (k : ℕ) :=
  ∃ D, Reads a g x D ∧ Budget D k

omit [Fintype X] in
theorem marked (H : Labels f a B h)
    (ha : Record a g (h+1) (rate k) m h p z)
    {y : Y} {w : U → ℝ} (hw : w ⬝ᵥ w ≤ 4)
    (hv : ∀ i, w ⬝ᵥ p i = (z x ⬝ᵥ p i)*(B y ⬝ᵥ (a i-a x))) :
    Works f p x y (z x + (Paths.signed f x y/2) • w) := by
  refine ⟨?_,?_,?_⟩
  · have hb : z x ⬝ᵥ z x ≤ 3 := by
      rw [ha.norm]
      exact exp_cap (by positivity) (by simp)
    apply (pair_cap _ _).trans
    rw [sq_smul,div_pow,_root_.LogRank.Angle.sign_square]
    linarith only [hw,hb]
  · rw [add_dotProduct,ha.self,smul_dotProduct,hv x,sub_self,dotProduct_zero]
    simp
  intro i hi
  rw [add_dotProduct,smul_dotProduct,smul_eq_mul,hv i,dotProduct_sub,H.sign i,H.sign x]
  simp only [Paths.signed,of_apply]
  cases hx : f x y <;> cases hy : f i y <;> simp [hx,hy] at hi ⊢ <;> ring

omit [Fintype X] in
theorem good_columns (H : Labels f a B h) (hk : 0 < k)
    (ha : Record a g (h+1) (rate k) m h p z) (he : Ready a g x k) :
    Fintype.card Y ≤ 2*(univ.filter fun y => ∃ w, Works f p x y w).card := by
  obtain ⟨D,hr,hp⟩ := he
  obtain ⟨hr₀,hr₁,hc⟩ := rate_ok hk
  have hh := hp.sum (H.unit x) (by positivity) hr₀ hr₁ hc
    (show 0 < (h:ℝ)+1 by positivity) h (by linarith) H.second (by positivity)
  have hi : (Fintype.card I:ℝ) ≤ (2:ℝ)^h := by exact_mod_cast H.card
  have hl : 1+(Fintype.card I:ℝ)/2^h ≤ 2 := by
    linarith only [(div_le_one (by positivity)).mpr hi]
  choose w hw hv using fun y => ha.read x D hr (B y)
  have he' := (sum_le_sum (s := univ) fun y _ => hw y).trans
    (hh.trans (mul_le_mul_of_nonneg_left hl (by positivity)))
  apply (many _ (fun y => Angle.nn (w y)) he').trans
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro y hy
  obtain ⟨hy,hc⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨hy,_,marked H ha hc (hv y)⟩

end LogRank.SwapBasis
