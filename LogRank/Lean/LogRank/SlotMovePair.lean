module

public import LogRank.SlotMoveRead

/-! A common pair of addresses defeats every low-width choice of the two masks. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.SlotMove

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real PairBlock StatePick
variable {s t ρ : ℝ}

open SlotTable PairLaw
variable {D : Type} [Fintype D] [Nonempty D] [Fintype I] [Fintype J]

theorem pair_of (hm : 0 < m) (a b : Fin m → Fin m → ℝ)
    (ha : ∀ p, (∑ q, a p q) ≤ s) (hb : ∀ q, (∑ p, b q p) ≤ s) :
    ∃ p q, a p q + b q p ≤ 2*s/m := by
  have : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  have h : 0 < (m:ℝ) := by positivity
  have hv (f : Fin m → Fin m → ℝ) (hf : ∀ i, (∑ j, f i j) ≤ s) :
      mean (fun i => mean (f i)) ≤ s/m := by
    apply PairLaw.cap
    intro i
    rw [as_sum,Fintype.card_fin]
    exact div_le_div_of_nonneg_right (hf i) h.le
  have hs : mean (fun p => mean (fun q => a p q + b q p)) ≤ 2*s/m := by
    simp only [PairLaw.plus]
    rw [← PairLaw.flip b]
    linarith only [hv a ha,hv b hb,show 2*s/(m:ℝ) = s/m+s/m from by ring]
  have h₀ (f : Fin m → ℝ) : ∃ p, f p ≤ mean f := by
    obtain ⟨p,_,hp⟩ := exists_min_image univ f univ_nonempty
    exact ⟨p,(PairLaw.const (X := Fin m) (f p)).symm.trans_le
      (PairLaw.mono fun j => hp j (mem_univ _))⟩
  obtain ⟨p,hp⟩ := h₀ (fun p => mean (fun q => a p q + b q p))
  obtain ⟨q,hq⟩ := h₀ (fun q => a p q + b q p)
  exact ⟨p,q,hq.trans (hp.trans hs)⟩

theorem bound {P : Matrix (Input m D) I ℝ} {Q : Matrix (Input m D) J ℝ}
    {H : D → D → Bool} (hw : Walsh (Paths.signed H)) (hm : 0 < m)
    (hp : ∀ i, P i ⬝ᵥ P i = 1) (hq : ∀ j, Q j ⬝ᵥ Q j = 1)
    (hr : P.rank ≤ 2^k) (hs : Q.rank ≤ 2^k)
    (hl : Lift (Paths.signed (table m H)) P Q t) (ht : 0 ≤ t) :
    √(Fintype.card D:ℝ) * (1-4*(1+(k:ℝ))/m) ≤ t := by
  choose R hR h₁ using read_side hp hr
  choose T hT h₂ using read_side hq hs
  obtain ⟨p,q,he⟩ := pair_of hm (fun p q => 1 - agreement (stack (R p q)))
    (fun q p => 1 - agreement (stack (T q p))) h₁ h₂
  have hl' := fixed hl ht (hR p q) (hT q p)
  apply le_trans _ (hw.loss (fun i y => Angle.sign_square H i y) ht hl'
    ((hR p q).unit (fun u => hp (p,u))) ((hT q p).unit (fun u => hq (q,u))))
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left
    (he.trans_eq (by ring)) _) (by positivity)

end LogRank.SlotMove
