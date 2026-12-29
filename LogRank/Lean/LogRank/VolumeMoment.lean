module

public import LogRank.VolumeRoot
public import LogRank.VolumeWeak

/-! Bound the nuclear norm from the total squared volume at each order up to the actual rank. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Volume

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real


variable [Fintype X] [Fintype Y] {M : Matrix X Y ℝ} {W : ℝ}

def Moments (M : Matrix X Y ℝ) (W : ℝ) : Prop :=
  ∀ k : ℕ, 0 < k → k ≤ M.rank →
    (∑ y : Fin k → Y, ∑ x : Fin k → X, (M.submatrix x y).det^2) ≤ (W^k)^2

theorem least (hk : 0 < k) (hw : 0 ≤ W) (z : Fin k → ℝ) (hz : ∀ i, 0 ≤ z i)
    (h : ((k.factorial:ℝ) * ∏ i, z i)^2 ≤ (W^k)^2) :
    ∃ i, k*z i ≤ 4*W := by
  have ht := le_of_sq_le_sq h (pow_nonneg hw _)
  let _ : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  obtain ⟨i,_,hi⟩ := univ.exists_min_image z univ_nonempty
  have hp : z i ^ k ≤ ∏ j, z j := by
    have hx := prod_le_prod₀ (s := univ) (fun _ _ => hz i) hi
    simpa using hx
  refine ⟨i,?_⟩
  apply le_of_pow_le_pow_left₀ (by omega : k ≠ 0) (by positivity)
  have ha : (k:ℝ)^k ≤ 4^k*k.factorial := by exact_mod_cast FourTree.factorial_price k
  rw [mul_pow,mul_pow]
  apply (mul_le_mul ha hp (pow_nonneg (hz i) _) (by positivity)).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ht (by positivity)

theorem Moments.weak [DecidableEq X] (hm : Moments M W) (hw : 0 ≤ W)
    (U : Matrix X X ℝ) (s : X → ℝ) (hu : Uᵀ*U = 1)
    (he : Uᵀ*(M*Mᵀ)*U = diagonal (fun i => s i * s i)) (hp : ∀ i, 0 ≤ s i)
    (hr : (univ.filter fun i => s i ≠ 0).card ≤ M.rank) :
    Weak s (4*W) := by
  intro S hs
  by_cases hx : ∃ i ∈ S, s i = 0
  · obtain ⟨i,hi,hh⟩ := hx
    exact ⟨i,hi,by rw [hh,mul_zero];positivity⟩
  have hle : S.card ≤ M.rank := le_trans (card_le_card (show S ⊆ univ.filter fun i => s i ≠ 0 from
    fun i hi => mem_filter.mpr ⟨mem_univ _,fun h => hx ⟨i,hi,h⟩⟩)) hr
  let p := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let e : Fin S.card ↪ X := p.toEmbedding.trans (Function.Embedding.subtype _)
  have hh := (lower (observe e U) M (ortho hu e)).trans (hm _ hs.card_pos hle)
  rw [measure e M s he,Fintype.card_fin,← mul_pow] at hh
  obtain ⟨i,hi⟩ := least hs.card_pos hw (s ∘ e) (fun i => hp _) hh
  exact ⟨e i,(p i).property,hi⟩

end LogRank.Volume
