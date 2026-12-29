module

public import LogRank.SpectrumFrame

/-! To bound the trace inside any prescribed short frame one needs only the ordered minor moments through the frame dimension. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Spectrum

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Volume Angle Real Erasure
variable {s j a z : ℕ} {B' L δ : ℝ} {f : X → Y → Bool}

variable [Fintype X] [Fintype Y] {M : Matrix X Y ℝ} {W : ℝ}

def energy (M : Matrix X Y ℝ) (k : ℕ) :=
  ∑ y : Fin k → Y, ∑ x : Fin k → X, (M.submatrix x y).det^2

def Budget (M : Matrix X Y ℝ) (r : ℕ) (W : ℝ) :=
  ∀ k : ℕ, 0 < k → k ≤ r → energy M k ≤ (W^k)^2

theorem Budget.weak (hm : Budget M r W) (hw : 0 ≤ W)
    (P : Matrix (Fin m) X ℝ) (ho' : P*Pᵀ = 1) (hr' : (P*M).rank ≤ r)
    (U : Matrix (Fin m) (Fin m) ℝ) (s : Fin m → ℝ) (hu : Uᵀ*U = 1)
    (he : Uᵀ*(P*M*(P*M)ᵀ)*U = diagonal (fun i => s i * s i)) (hp : ∀ i, 0 ≤ s i)
    (hr : (univ.filter fun i => s i ≠ 0).card ≤ (P*M).rank) :
    Weak s (4*W) := by
  intro S hs
  by_cases hx : ∃ i ∈ S, s i = 0
  · obtain ⟨i,hi,hh⟩ := hx
    exact ⟨i,hi,by rw [hh,mul_zero];positivity⟩
  have hle : S.card ≤ (P*M).rank := le_trans (card_le_card (show S ⊆ univ.filter fun i => s i ≠ 0 from
    fun i hi => mem_filter.mpr ⟨mem_univ _,fun h => hx ⟨i,hi,h⟩⟩)) hr
  let p := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let e : Fin S.card ↪ Fin m := p.toEmbedding.trans (Function.Embedding.subtype _)
  have ho : (observe e U * P)*(observe e U * P)ᵀ = 1 := by
    rw [transpose_mul,← Matrix.mul_assoc,Matrix.mul_assoc _ P Pᵀ,ho',Matrix.mul_one,ortho hu]
  have ht := hle.trans hr'
  have hh := (lower (observe e U*P) M ho).trans (hm _ hs.card_pos ht)
  rw [Matrix.mul_assoc (observe e U) P M] at hh
  rw [measure e (P*M) s he,Fintype.card_fin,← mul_pow] at hh
  obtain ⟨i,hi⟩ := least hs.card_pos hw (s ∘ e) (fun i => hp _) hh
  exact ⟨e i,(p i).property,hi⟩

end LogRank.Spectrum
