module

public import LogRank.SlotMixFamily

/-! Choose a common pair of addresses using just the ranks of the two given masks. -/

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
  {a : T → D → D → ℝ} {P : Matrix (Words m (T × D)) I ℝ}

def fee (m k : ℕ) (M : ℝ) := (m:ℝ)/M + 4*(1+(k:ℝ))/Real.log M

def Good (a : T → D → D → ℝ) (P : Matrix (Words m (T × D)) I ℝ) (q : Fin m) :=
  ∃ e : T × D → Words m (T × D) → Words m (T × D),
    (∀ z v, e z v q = z) ∧
      deviation (rowsAt a (Words m (T × D))) (samples P e) ≤ 1/4

theorem Family.pick (ha : Family a) (hp : ∀ i, P i ⬝ᵥ P i = 1) (hr : P.rank ≤ 2^k)
    (hM : 0 < M) (hl : 4 ≤ Real.log M) (hs : M / √(Fintype.card T:ℝ) ≤ 1/8) :
    ∃ g : Fin m → ℝ, (∀ q, 0 ≤ g q) ∧ (∑ q, g q) ≤ fee m k M ∧
      ∀ q, g q ≤ 1/16384 → Good a P q := by
  obtain ⟨e,R,W,V,he,_,hm,hw,hh,hv,hb⟩ := SlotSmooth.bound P hp hr hl hM
  refine ⟨fun q => mean (fun z => mass (W q z - V q z * R q)),
    fun _ => PairLaw.nn_of fun z => mass_nn _,?_,?_⟩
  · simpa only [Fintype.card_fin,fee] using hb
  intro q hq
  exact ⟨e q,he q,ha.small hp (hm q) (hw q) (hh q) (hv q) hM.le hs hq⟩

theorem Family.pair {b : T → D → D → ℝ} {P : Matrix (Input m (T × D)) I ℝ}
    [Fintype J] {Q : Matrix (Input m (T × D)) J ℝ}
    (ha : Family a) (hb : Family b) (hp : ∀ i, P i ⬝ᵥ P i = 1)
    (hq : ∀ j, Q j ⬝ᵥ Q j = 1) (hr : P.rank ≤ 2^k) (hr' : Q.rank ≤ 2^k)
    (hm : 0 < m) (hM : 0 < M) (hl : 4 ≤ Real.log M)
    (hs : M / √(Fintype.card T:ℝ) ≤ 1/8) (hf : 2 * fee m k M / m ≤ 1/16384) :
    ∃ p q, Good a (side P p) q ∧ Good b (side Q q) p := by
  choose g hg h₁ h₂ using fun p : Fin m => ha.pick (P := side P p) (fun u => hp (p,u))
    ((rank_submatrix_le P _ _).trans hr) hM hl hs
  choose v hv h₃ h₄ using fun q : Fin m => hb.pick (P := side Q q) (fun u => hq (q,u))
    ((rank_submatrix_le Q _ _).trans hr') hM hl hs
  obtain ⟨p,q,hs⟩ := SlotMove.pair_of hm g v h₁ h₃
  exact ⟨p,q,h₂ p q ((le_add_of_nonneg_right (hv q p)).trans (hs.trans hf)),
    h₄ q p ((le_add_of_nonneg_left (hg p q)).trans (hs.trans hf))⟩

end LogRank.SlotMix
