module

public import SignCompetition.Circuit
public import Mathlib.LinearAlgebra.Lagrange

/-! Continuous coefficient recovery. Interpolation nodes are used for
the inverse only. All errors still use the whole pair of intervals. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Polynomial SignBudget

namespace SignCompetition.Four

variable {b : ℝ}

def node (b : ℝ) (j : ℕ) : ℝ := 1 - (1-b)/((j:ℝ)+1)

def point (hb : b < 1) (j : ℕ) : Icc b 1 :=
  ⟨node b j, by
    have h : 0 < 1-b := sub_pos.mpr hb
    have hle := div_le_self h.le (show 1 ≤ (j:ℝ)+1 by simp)
    exact ⟨by unfold node; linarith, sub_le_self _ (by positivity)⟩⟩

theorem node_inj (hb : b < 1) : Function.Injective (node b) := by
  intro i j he
  have hd := sub_pos.mpr hb
  unfold node at he
  have h : (1 - b) / ((i:ℝ) + 1) = (1 - b) / ((j:ℝ) + 1) := sub_right_injective he
  field_simp at h
  exact_mod_cast (show (i:ℝ) = j by nlinarith)

def interpolate (hb : b < 1) (u : Trace b) : Poly :=
  Lagrange.interpolate (Finset.range 17) (node b) fun j => (u (point hb j)).1

theorem interpolate_view (hb : b < 1) {p : Poly} (hd : p.natDegree ≤ 16) :
    interpolate hb (view b p) = p := by
  symm
  exact Lagrange.eq_interpolate (node_inj hb).injOn (s := Finset.range 17) (by
    rw [Finset.card_range]
    exact p.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hd)))

theorem continuous_shifted_coeff {T : Type*} [TopologicalSpace T] (hb : b < 1)
    {u : T → Trace b} {a : T → ℝ} {t : T} (hu : ContinuousAt u t) (ha : ContinuousAt a t)
    (i : ℕ) : ContinuousAt (fun s => (taylor (a s) (interpolate hb (u s))).coeff i) t := by
  simp only [interpolate, Lagrange.interpolate_apply, map_sum, finsetSum_coeff,
    taylor_mul, taylor_C, coeff_C_mul, taylor_coeff]
  have hc : Continuous (fun s : Trace b × ℝ => ∑ j ∈ Finset.range 17,
      (s.1 (point hb j)).1 * (hasseDeriv i (Lagrange.basis (Finset.range 17) (node b) j)).eval s.2) :=
    continuous_finsetSum _ fun j _ => (continuous_fst.eval continuous_const).fst.mul
      ((hasseDeriv i (Lagrange.basis (Finset.range 17) (node b) j)).continuous.comp continuous_snd)
  exact hc.continuousAt.comp (hu.prodMk_nhds ha)

theorem continuous_read_coeff (hb : b < 1) (i : ℕ) :
    Continuous (fun u => (interpolate hb u).coeff i) := by
  simp only [interpolate, Lagrange.interpolate_apply, finsetSum_coeff, coeff_C_mul]
  exact continuous_finsetSum _ fun j _ =>
    (continuous_id.eval continuous_const).fst.mul continuous_const

end SignCompetition.Four
