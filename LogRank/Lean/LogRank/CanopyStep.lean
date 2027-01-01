module

public import LogRank.CanopySet

/-! One more factor may use any index of the surviving population, including previously used indices. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Canopy

open Finset Real
open scoped Classical
open Matrix Moment Compression
variable {H J X Y Z : Type} [Fintype H] [Fintype J] [Fintype Z]
    {U V : Finset X} {T W : Finset Y} {K : ℕ} {c R δ L : ℝ}


variable {k n d e g p q m : ℕ}

variable {x : X → H → ℝ}

def Fault (K : ℕ) (x : X → H → ℝ) (Q : Matrix Z (H × J) ℝ)
    (A B : Matrix J J ℝ) (i : X) : Prop :=
  ∃ v : J → ℝ, 2 * test A v + 4/(K:ℝ)^2400 * test B v < test Q (tens (x i) v)

theorem branch_step {Q : Matrix Z (Deck H J (m+1)) ℝ}
    {A B : Matrix (Deck H J m) (Deck H J m) ℝ} {S : Finset X}
    (hk : 0 < K) (hr : 0 < R)
    (ht : (K:ℝ)^4000 * ((K:ℝ)^2400)^n ≤ R * (K:ℝ)^2400)
    (ha : Angle.mass A ≤ Angle.mass Q * (K:ℝ)^4000 / R)
    (hb : Angle.mass B ≤ Angle.mass Q * (K:ℝ)^2400)
    (hA : Safe K n x V A) (hB : Safe K n x S B) :
    Safe K n x ((V ∩ S) ∩ (U.filter fun j => ¬ Fault K x Q A B j)) Q := by
  intro i hi v hv
  obtain ⟨_,hj⟩ := mem_inter.mp (hi m (by omega))
  have hx := le_of_not_gt fun hg => (mem_filter.mp hj).2 ⟨branch x i v m,hg⟩
  rw [pow_succ']
  exact rating (by positivity) hr ht (Angle.mass_nn _)
    (pow_nonneg (rate_nonneg (by positivity) n) m) ha hb
    (hA i (hi.prev (inter_subset_left.trans inter_subset_left)) v hv)
    (hB i (hi.prev (inter_subset_left.trans inter_subset_right)) v hv)
    (test_nonneg _ _) hx

end LogRank.Canopy
