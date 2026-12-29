module

public import LogRank.SlotDualRobust
public import LogRank.SlotMenuCore

/-! Fix the addresses before the adversary chooses the perturbed response, tolerance and factor price. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.SlotDual

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real PairBlock StatePick SlotEntropy PairLaw
open scoped Kronecker
variable {D T : Type} {s t ε Γ : ℝ}

open SlotMove SlotMix SlotMenu
variable [Fintype D] [Nonempty D] [Fintype T] [Nonempty T] [Fintype I] [Fintype J]
  {a b : T → D → D → ℝ} {G : T × D → T × D → ℝ}
  {P : Matrix (Words m (T × D)) I ℝ} {Q : Matrix (Words m (T × D)) J ℝ}

theorem selected (ha : Family a) (hb : Family b)
    (hs : ∀ i y, G i y = √(Fintype.card D:ℝ) * (a i.1 i.2 ⬝ᵥ b y.1 y.2))
    (hp : ∀ i, P i ⬝ᵥ P i = 1) (hq : ∀ j, Q j ⬝ᵥ Q j = 1)
    {p q : Fin m} (h₁ : Good a P q) (h₂ : Good b Q p)
    {F : Words m (T × D) → Words m (T × D) → ℝ}
    (ht : 0 ≤ t) (hz : Lift F P Q t) (he : 0 ≤ ε)
    (hd : ∀ x y, |query G p q x y - F x y| ≤ ε) :
    √(Fintype.card D:ℝ) * (3/4 - ε) ≤ t := by
  obtain ⟨e,he',hu⟩ := h₁
  obtain ⟨g,hg',hv⟩ := h₂
  let U := Words m (T × D)
  let l := fun i : (T × D) × U => e i.1 i.2
  let r := fun y : (T × D) × U => g y.1 y.2
  have h : Lift (fun i y => F (l i) (r y)) (samples P e) (samples Q g) t :=
    ProductRate.pull hz l r
  have hh (i y : (T × D) × U) : |G i.1 y.1 - F (l i) (r y)| ≤ ε := by
    simpa only [query,l,r,he',hg'] using hd (l i) (r y)
  have h' := robust (ha.rows U) (hb.rows U) (P := samples P e) (Q := samples Q g)
    (fun i => hp (l i)) (fun y => hq (r y)) (Real.sqrt_nonneg (Fintype.card D:ℝ))
    (F := fun i y => G i.1 y.1) (fun i y => hs i.1 y.1) ht h he hh
  have h₀ : (3:ℝ)/4 ≤ 1-(deviation (rowsAt a U) (samples P e) +
      deviation (rowsAt b U) (samples Q g))/2 := by linarith only [hu,hv]
  have hl := (mul_le_mul_of_nonneg_left h₀ (Real.sqrt_nonneg (Fintype.card D:ℝ))).trans h'
  linarith only [hl]

theorem force (ha : Family a) (hb : Family b)
    (hs : ∀ i y, G i y = √(Fintype.card D:ℝ) * (a i.1 i.2 ⬝ᵥ b y.1 y.2))
    {P : Matrix (SlotTable.Input m (T × D)) I ℝ} {Q : Matrix (SlotTable.Input m (T × D)) J ℝ}
    (hp : ∀ i, P i ⬝ᵥ P i = 1) (hq : ∀ j, Q j ⬝ᵥ Q j = 1)
    (hr : P.rank ≤ 2^k) (hr' : Q.rank ≤ 2^k)
    (hm : 0 < m) {M : ℝ} (hM : 0 < M) (hd : 4 ≤ Real.log M)
    (hv : M / √(Fintype.card T:ℝ) ≤ 1/8) (hf : 2 * fee m k M / m ≤ 1/16384) :
    ∃ p q : Fin m, ∀ (F : Words m (T × D) → Words m (T × D) → ℝ)
      (t ε : ℝ), 0 ≤ t → Lift F (side P p) (side Q q) t → 0 ≤ ε →
        (∀ x y, |query G p q x y - F x y| ≤ ε) →
          √(Fintype.card D:ℝ) * (3/4 - ε) ≤ t := by
  obtain ⟨p,q,h₁,h₂⟩ := ha.pair hb hp hq hr hr' hm hM hd hv hf
  exact ⟨p,q,fun _ _ _ => selected ha hb hs (fun i => hp (p,i)) (fun y => hq (q,y)) h₁ h₂⟩

end LogRank.SlotDual
