module

public import LogRank.BlockCommMark

/-! Every qualifying row contributes at least half the columns, using the same fixed alphabet. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.BlockComm

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real BlockTilt BlockQuad ColumnCost
variable {s t l α β ρ γ : ℝ}

variable [Fintype I] [Fintype X] [Fintype Y] {f : X → Y → Bool}
 {a : X → I → ℝ} {B : Y → I → ℝ}

variable [Fintype U] {p z : X → U → ℝ} {x : X}

omit [Fintype X] in
theorem columns (H : Labels f a B h) (hk : 0 < k)
    (ha : Data a (h+1) (rate k) m h p z) (he : Solves a x k) :
    Fintype.card Y ≤ 2*(univ.filter fun y => ∃ w, Works f p x y w).card := by
  obtain ⟨R,D,hr,hp⟩ := he
  obtain ⟨hr₀,hr₁,hc⟩ := rate_ok hk
  have hh := hp.sum (by positivity) hr₀ hr₁ hc
    (show 0 < (h:ℝ)+1 by positivity) h (by linarith) H.second (by positivity)
  have hi : (Fintype.card I:ℝ) ≤ (2:ℝ)^h := by exact_mod_cast H.card
  have hl : 1+(Fintype.card I:ℝ)/2^h ≤ 2 := by
    linarith only [(div_le_one (by positivity)).mpr hi]
  choose w hw hv using fun y => ha.read x R D hr (B y)
  have he' := (sum_le_sum (s := univ) fun y _ => hw y).trans
    (hh.trans (mul_le_mul_of_nonneg_left hl (by positivity)))
  apply (many _ (fun y => Angle.nn (w y)) he').trans
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro y hy
  obtain ⟨hy,hc⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨hy,_,mark H ha hc (hv y)⟩

end LogRank.BlockComm
