module

public import LogRank.FastInvMonitor
public import LogRank.DeepReadCharge

/-! Test the exact quadratic in every order after all changes of coordinates. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square

open Equiv Finset Matrix
open Jet Compression

variable {X Z L : Type} [Fintype Z] {d k : ℕ} {q f : Key Z d → ℝ}
    {c u ε : ℝ}

theorem monitored_all_of_scalar (z : X → Z → ℝ) (x : X)
    (hc : 0 < c) (hu : c^2 * u ≤ ε^2)
    (hm : ∀ s, 1 ≤ s → s ≤ 2*k → ∀ H : Op Z d, Moment.Contractive H →
      (∀ i, H.col i ∈ positive z x) →
      measure H (c⁻¹ • scalarColumn q) s ≤ u * Angle.mass H) :
    MonitoredAll z x q k ε := by
  intro s hs hsk H hh hp
  have ht := hm s hs hsk H hh hp
  rw [scalarColumn_measure,inv_pow,inv_mul_le_iff₀ (sq_pos_of_pos hc),← mul_assoc] at ht
  have hb : 0 ≤ Angle.mass H := by rw [Angle.mass_sum]; positivity
  exact ht.trans (mul_le_mul hu (le_add_of_nonneg_left zero_le_one) hb (sq_nonneg _))

end LogRank.Square

namespace LogRank.Rounds

open Finset Matrix Real Filter
variable {I X Y Z L : Type} {b n k d t m c r j : ℕ}

open Jet Compression
open scoped Classical
variable {V V' : Type} [Fintype Z] [Fintype I] [Fintype V] [Fintype V']
    {z : X → Z → ℝ} {z' : X → V → ℝ} {z'' : X → V' → ℝ}
    {T U : X → Finset Y}



variable {A : ℝ}

theorem deep_monitor_all {f : X → Y → Key Z d → ℝ} {a : X → Y → ℝ}
    {e : Recoding z z' d} (hb : 2^limit (2*k) ≤ b) (hd : d ≤ 2^(3*k))
    (ht : SafeRead e (fun x y => testColumn (f x y) (a x y)) U (2*k) b)
    (x : X) (y : Y) (hy : y ∈ U x) (hA : 1 ≤ A) (hk : 2*(k:ℝ) ≤ A) :
    let p := damp V d A *ᵥ e.op *ᵥ f x y
    Square.MonitoredAll (A • z') x (concat p p + a x y • p) k (precision b) := by
  dsimp only
  apply Square.monitored_all_of_scalar _ _ (normPrice_pos d)
    (u := slotCost (2*k) b) (short_charge hb hd)
  intro s _ hs H hh hp
  have he := ((Recoding.enlarge z' d hA).restrict H x hh hp).2.2
  change ∀ i, ((damp V d A)ᵀ * H).col i ∈ positive z' x at he
  rw [damp_symm] at he
  have ha : (s:ℝ) ≤ A := by
    apply le_trans _ hk
    exact_mod_cast hs
  have h := ht x y hy A hA H hh he s hs ha
  simp only [testColumn,Square.scalarColumn_measure,e.read,e.quad,
    scale_read,mulVec_add,mulVec_smul,scale_concat] at h
  rwa [Square.scalarColumn_measure]

theorem deep_monitor {f : X → Y → Key Z d → ℝ} {a : X → Y → ℝ}
    {e : Recoding z z' d} (hb : 2^limit (2*k) ≤ b) (hd : d ≤ 2^(3*k))
    (ht : SafeRead e (fun x y => testColumn (f x y) (a x y)) U (2*k) b)
    (x : X) (y : Y) (hy : y ∈ U x) (hA : 1 ≤ A) (hk : 2*(k:ℝ) ≤ A) :
    let p := damp V d A *ᵥ e.op *ᵥ f x y
    Square.Monitored (A • z') x (concat p p + a x y • p) k (precision b) := by
  exact (deep_monitor_all hb hd ht x y hy hA hk).even

end LogRank.Rounds
