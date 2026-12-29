module

public import LogRank.SlotMixPick

/-! Every full-table lift pays a fixed fraction of the signal amplitude, for arbitrary rank-limited masks. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.SlotMix

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real PairBlock StatePick SlotEntropy PairLaw
open scoped Kronecker
variable {D T : Type} {s t M : ℝ}

open SlotVariance SlotMove SlotTable
variable [Fintype D] [Fintype I] [Fintype T] [Nonempty T] [Nonempty D]
  {a : T → D → D → ℝ}
variable {b : T → D → D → ℝ} [Fintype J] {Γ : ℝ}
  {P : Matrix (Input m (T × D)) I ℝ} {Q : Matrix (Input m (T × D)) J ℝ}
  {H : T × D → T × D → Bool}

theorem located (ha : Family a) (hb : Family b)
    (hg : 0 < Γ) (ht : 0 ≤ t)
    (he : ∀ i y, Paths.signed H i y = Γ * (a i.1 i.2 ⬝ᵥ b y.1 y.2))
    (hp : ∀ i, P i ⬝ᵥ P i = 1) (hq : ∀ j, Q j ⬝ᵥ Q j = 1)
    (hl : Lift (Paths.signed (table m H)) P Q t)
    {p q : Fin m} (h₁ : Good a (side P p) q) (h₂ : Good b (side Q q) p) :
    Γ * (3/4) ≤ t := by
  obtain ⟨e,he',hu⟩ := h₁
  obtain ⟨g,hg',hv⟩ := h₂
  let W := Words m (T × D)
  let f := fun i y : (T × D) × W => Paths.signed H i.1 y.1
  have hl' : Lift f (samples (side P p) e) (samples (side Q q) g) t := by
    have h := ProductRate.pull hl (fun i : (T × D) × W => (p,e i.1 i.2))
      (fun y : (T × D) × W => (q,g y.1 y.2))
    have hf : (fun i y : (T × D) × W =>
        Paths.signed (table m H) (p,e i.1 i.2) (q,g y.1 y.2)) = f := by
      funext i y
      change Paths.signed H (e i.1 i.2 q) (g y.1 y.2 p) = _
      rw [he',hg']
    rw [hf] at h
    exact h
  have hf (i y : (T × D) × W) :
      f i y = Γ * (rowsAt a W i ⬝ᵥ rowsAt b W y) := he i.1 y.1
  apply le_trans _ (price hg ht hf hl' (ha.rows W) (hb.rows W)
    (fun i => hp (p,e i.1 i.2)) (fun y => hq (q,g y.1 y.2)))
  exact mul_le_mul_of_nonneg_left (by linarith only [hu,hv]) hg.le

theorem lower (ha : Family a) (hb : Family b)
    (hg : 0 < Γ) (ht : 0 ≤ t)
    (he : ∀ i y, Paths.signed H i y = Γ * (a i.1 i.2 ⬝ᵥ b y.1 y.2))
    (hp : ∀ i, P i ⬝ᵥ P i = 1) (hq : ∀ j, Q j ⬝ᵥ Q j = 1)
    (hr : P.rank ≤ 2^k) (hr' : Q.rank ≤ 2^k)
    (hl : Lift (Paths.signed (table m H)) P Q t)
    (hm : 0 < m) (hM : 0 < M) (hd : 4 ≤ Real.log M)
    (hs : M / √(Fintype.card T:ℝ) ≤ 1/8) (hf : 2 * fee m k M / m ≤ 1/16384) :
    Γ * (3/4) ≤ t := by
  obtain ⟨_,_,hf,hg'⟩ := ha.pair hb hp hq hr hr' hm hM hd hs hf
  exact located ha hb hg ht he hp hq hl hf hg'

end LogRank.SlotMix
