module

public import RA18.UnitRows
public import RA18.CliqueComplement
public import RA18.ComplementEnds
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The extremal test restricted to ordinary Euclidean unit rows.
At rank three it suffices to treat one finite size with variable weights. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight
open Matrix Finset
variable {ι : Type} [Fintype ι] {r s n : ℕ}
    {A : Matrix ι (Fin r) ℝ} {B : Matrix ι (Fin s) ℝ} {w : ι → ℝ}
open scoped Classical

def unitTest (r n : ℕ) : Prop :=
  ∀ (A : Frame n r) (w : Fin n → ℝ),
    Function.Injective A.mulVec → LinearIndependent ℝ (moment A) →
    (∀ i, sq (A i) = 1) → (∀ i, 0 < w i) → ∑ i, w i = 1 → Selects A w

theorem weighted_unit_test (hm : Weighted r) (n : ℕ) : unitTest r n :=
  fun A w hi _ _ hw h => hm A w hi hw h.le

theorem excludes_unit {A : Frame n r} {w : Fin n → ℝ} (he : Extremal A w)
    (ha : ∀ i, sq (A i) = 1) : ¬ unitTest r n := by
  have hw := he.minimum.pos
  have hn := he.lower
  have : Nonempty (Fin n) := Fintype.card_pos_iff.mp (by rw [Fintype.card_fin];omega)
  let c := ∑ i, w i
  have hp : 0 < c := sum_pos (fun i _ => hw i) univ_nonempty
  have hc : c < 1 := he.budget
  intro h
  have hu : ∑ i, c⁻¹*w i = 1 := by rw [← mul_sum]; exact inv_mul_cancel₀ hp.ne'
  obtain ⟨S,hS,hv⟩ := h A _ he.minimum.full he.independent ha
    (fun i => mul_pos (inv_pos.mpr hp) (hw i)) hu
  obtain ⟨x,hx,hg⟩ := he.minimum.lost S hS
  have hh := hv x
  simp only [mul_assoc,← mul_sum] at hh
  have hcost := cost_pos he.minimum.full hw hx
  exact ((lt_mul_of_one_lt_left hcost ((one_lt_inv₀ hp).mpr hc)).trans_le hh).not_ge
    (sub_nonpos.mp hg)

theorem unit_reduction :
    Original ↔ ∀ r n, 3 ≤ r → 2*r ≤ n → n ≤ r*(r+1)/2 → unitTest r n := by
  refine ⟨fun ho r n hr _ _ => weighted_unit_test (weighted_of_original ho (by omega : 1 ≤ r)) n,
    fun h => ?_⟩
  by_contra hn
  obtain ⟨r,n,A,w,hr,h₁,h₂,he,hu⟩ := failure_iff_unit_rows.mp hn
  exact excludes_unit he hu (h r n hr h₁ h₂)

theorem unit_triple : Weighted 3 ↔ unitTest 3 6 := by
  refine ⟨fun h => weighted_unit_test h 6, fun h => ?_⟩
  by_contra hf
  have ho : ¬ Original := fun he => hf (weighted_of_original he (by decide : 1 ≤ 3))
  obtain ⟨r,n,A,w,hr,hl,hu,he,hunit⟩ := failure_iff_unit_rows.mp ho
  have hs : r=3 := by
    by_contra hn
    exact hf (he.smaller 3 (by decide) (by omega))
  subst r
  have hn := he.six
  subst n
  exact excludes_unit he hunit h

theorem unit_three_suffices (h : unitTest 3 6) (hr : 1 ≤ r) (hn : r < n)
    (hb : min r (n-r) ≤ 3) : Claim n r :=
  rank_or_corank_three hr hn hb (triple_reduction.mp (unit_triple.mpr h))

end RA18.Weight
