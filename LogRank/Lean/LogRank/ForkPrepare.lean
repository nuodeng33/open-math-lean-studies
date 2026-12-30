module

public import LogRank.ForkMinimum
public import LogRank.ForkCycle

/-! A single entropy minimization prepares all dyadic marginals without bounding the support. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Fork

open Finset Real
open scoped Classical
open LogRank.Spread
variable {A B C D I J G : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype I] [Fintype J] [Fintype G] [AddCommGroup G]
variable {u b t a e l m : ℝ} {n k : ℕ}

theorem entry {p w : Law G} (h0 : R w w = 0) (ha : 1 ≤ a)
    (hm : ∀ v : Law G, R v v = 0 → price p n a w ≤ price p n a (plus w v))
    (hj : k ≤ n) (v : Law G) (hv : R v v = 0) :
    a * (Fork.loss (doubled (plus p w) k) v - H w) ≤ H v - H w := by
  have ht := hm v hv
  unfold price at ht
  have hb := mul_le_mul_of_nonneg_left (bill_entry p w v hj) (zero_le_one.trans ha)
  have hc := mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr (H_plus_right w v))
  rw [Fork.loss,bare _ _ h0,exposed _ _ h0]
  linarith only [ht,hb,hc]

theorem prepare (p v : Law G) (hv : R v v = 0) (n : ℕ) (ha : 1 ≤ a) :
    ∃ w ∈ cone v, H w - H v ≤ a*((2:ℝ)^(n+1) * H p) ∧
      ∀ j ≤ n, ∀ z : Law G, R z z = 0 →
        a*(Fork.loss (doubled (plus p w) j) z - H w) ≤ H z - H w := by
  obtain ⟨w,hw,hm⟩ := minimize p v hv n a
  refine ⟨w,hw,?_,fun j hj => entry hw.1 ha (fun z hz => hm _ (grow hw hz)) hj⟩
  have hx := hm v ⟨hv,flat_entropy v hv⟩
  unfold price at hx
  have hn := zero_le_one.trans ha
  linarith only [hx,mul_nonneg hn (bill_nn p w n),mul_le_mul_of_nonneg_left (bill_le p v n) hn]

theorem prepare_all (p v : Law G) (hv : R v v = 0) (n : ℕ)
    (ha : 1 ≤ a) (he : (2:ℝ)^n * H p ≤ a*e) :
    ∃ w ∈ cone v, H w - H v ≤ a*((2:ℝ)^(n+1) * H p) ∧
      Regular (plus p w) n (H w) a e := by
  obtain ⟨w,hw,hc,hs⟩ := prepare p v hv n ha
  refine ⟨w,hw,hc,fun j hj => ⟨?_,hs j hj⟩⟩
  rw [bare _ _ hw.1]
  apply (sub_le_iff_le_add.mpr (entropy_add _ _)).trans
  exact (doubled_cost p j).trans
    ((mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) (entropy_nn p)).trans he)

end LogRank.Fork
