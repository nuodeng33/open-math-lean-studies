module

public import LogRank.VineyardCompress
public import LogRank.VineyardTensor

/-! A common rank-limited dictionary for all attainable targets. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Vineyard

open Finset Matrix Compression
open scoped Classical

variable {X I J K Y : Type} [Fintype X] [Fintype I] [Fintype J] [Fintype K] [Fintype Y]
    {z : X → I → ℝ} {r θ δ : ℝ} {D : ℕ} {B : Fin D → X → J → ℝ}

theorem thin (hr : 0 < r) (ht : 0 < θ) (ht' : θ ≤ 1)
    (hd : δ ≤ θ^(4*D)/r) (hz : ∀ x, en (z x) ≤ 1)
    (hb : ∀ n x, en (B n x) ≤ 1)
    (hc : ∀ v, en v ≤ 1 → r * ∑ x, (z x ⬝ᵥ v)^2 ≤ (Fintype.card X : ℝ))
    (ha : ∀ v, en v ≤ 1 →
      ((univ.filter fun x => θ^2 < |z x ⬝ᵥ v|).card : ℝ) ≤ δ * Fintype.card X)
    (A : Matrix X K ℝ) (M : Matrix X Y ℝ) (hm : (M.rank : ℝ) ≤ r) :
    ∃ L : Matrix X (Joint I J D) ℝ, L.rank ≤ M.rank ∧
      LinearMap.range L.mulVecLin ≤ LinearMap.range M.mulVecLin ⊔ LinearMap.range A.mulVecLin ∧
      Angle.mass L ≤ 2 * (Fintype.card X : ℝ) ∧
      ∀ (f : X → ℝ), f ∈ LinearMap.range M.mulVecLin →
        ∀ (a : K → ℝ) (b : Joint I J D → ℝ), A *ᵥ a + (tensor D θ z B) *ᵥ b = f →
          ∃ (c : K → ℝ) (d : Joint I J D → ℝ), A *ᵥ c + L *ᵥ d = f ∧
            en c + en d ≤ en a + en b := by
  let H := tensor D θ z B
  obtain ⟨P,hp,he,hk,hs,hf⟩ := compress_projected A H M
  refine ⟨H*P,(rank_mul_le_right _ _).trans hk,hs,?_,hf⟩
  have hn : (P.rank : ℝ) ≤ r := le_trans (by exact_mod_cast hk : (P.rank : ℝ) ≤ M.rank) hm
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,show (2:ℝ)^2 = 4 by norm_num]
  exact (mass_proj H hp he).trans ((mul_le_mul_of_nonneg_right hn (Angle.mass_nn _)).trans
    (tensor_mass hr ht ht' hd hz hb hc ha))

end LogRank.Vineyard
