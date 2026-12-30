module

public import LogRank.ForkNoise

/-! Price the entropy that remains after adding one uniform coset to every dyadic power. -/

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

def bill (p v : Law G) (n : ℕ) : ℝ :=
  ∑ j ∈ range (n+1), (H (plus (doubled p j) v)-H v)

def price (p : Law G) (n : ℕ) (a : ℝ) (v : Law G) : ℝ :=
  H v + a * Fork.bill p v n

theorem bill_nn (p v : Law G) (n : ℕ) : 0 ≤ Fork.bill p v n :=
  sum_nonneg fun _ _ => sub_nonneg.mpr (H_plus_right _ _)

theorem bill_le (p v : Law G) (n : ℕ) : Fork.bill p v n ≤ (2:ℝ)^(n+1) * H p := by
  have he (j : ℕ) : H (plus (doubled p j) v)-H v ≤ (2:ℝ)^j * H p :=
    (sub_le_iff_le_add.mpr (entropy_add _ _)).trans (doubled_cost p j)
  suffices hz : Fork.bill p v n + H p ≤ (2:ℝ)^(n+1) * H p from
    (le_add_of_nonneg_right (entropy_nn p)).trans hz
  induction n with
  | zero =>
    rw [Fork.bill,sum_range_one,zero_add,pow_one]
    linarith only [show H (plus (doubled p 0) v)-H v ≤ H p by simpa using he 0]
  | succ n ih =>
    rw [Fork.bill,sum_range_succ,pow_succ _ (n+1)]
    unfold Fork.bill at ih
    linarith only [ih,he (n+1)]

theorem bill_entry (p v w : Law G) (hj : k ≤ n) :
    (H (plus (doubled p k) v)-H v) - (H (plus (doubled p k) (plus v w))-H (plus v w))
    ≤ Fork.bill p v n - Fork.bill p (plus v w) n := by
  rw [Fork.bill,Fork.bill,← sum_sub_distrib]
  exact single_le_sum (f := fun j => (H (plus (doubled p j) v)-H v) -
    (H (plus (doubled p j) (plus v w))-H (plus v w)))
    (fun _ _ => sub_nonneg.mpr (noise_monotone _ _ _)) (mem_range.mpr (by omega))

def cone (v : Law G) := {w : Law G | R w w = 0 ∧ H (plus v w) = H w}

theorem grow {v w : Law G} (hw : w ∈ cone v) {z : Law G} (hz : R z z = 0) :
    plus w z ∈ cone v := by
  refine ⟨add_flat _ _ hw.1 hz,?_⟩
  rw [← plus_assoc]
  have hh := sum_drop v w z
  exact le_antisymm (by linarith only [hh,hw.2]) (by rw [plus_assoc];exact H_plus_right _ _)

theorem minimize (p : Law G) (v : Law G) (hv : R v v = 0) (n : ℕ) (a : ℝ) :
    ∃ w ∈ cone v, ∀ z ∈ cone v, price p n a w ≤ price p n a z := by
  let _ := compact_laws G
  have hR := (continuous_R G).comp (continuous_id.prodMk continuous_id)
  have hL (q : Law G) : Continuous (fun z => H (plus q z)) :=
    (continuous_H G).comp ((continuous_plus G).comp (continuous_const.prodMk continuous_id))
  have hC : IsClosed (cone v) :=
    (isClosed_eq hR continuous_const).inter (isClosed_eq (hL v) (continuous_H G))
  have hp : Continuous (price p n a) := by
    exact (continuous_H G).add (continuous_const.mul
      (continuous_finsetSum _ fun j _ => (hL (doubled p j)).sub (continuous_H G)))
  exact hC.isCompact.exists_isMinOn (show (cone v).Nonempty from
    ⟨v,hv,flat_entropy v hv⟩) hp.continuousOn

end LogRank.Fork
