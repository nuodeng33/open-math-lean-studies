module

public import RankCompetition.NR01.TransferOneOverlap
public import RankCompetition.NR01.TransferOverlapLine
public import RankCompetition.NR01.TransferGoldenPair
public import RankCompetition.NR01.TransferVisible

/-! A width estimate when the spans of the columns on opposite
sides of a cut intersect in dimension at most one. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Module Real
open scoped Classical

namespace RankCompetition.NR01.Transfer
open RankCompetition.NR01.Odd Odd.Gon

variable {n r : ℕ}

def restrictedMap (p : Pair n r) (B : Finset (Fin r)) : Fibers.Map n B where
  toFun x := ∑ k : B, x k • (fun j => p.H j k.val)
  map_add' x y := by simp [add_smul,sum_add_distrib]
  map_smul' a x := by simp [mul_smul,smul_sum]

lemma restricted_positive (p : Pair n r) (B : Finset (Fin r)) :
    Fibers.Positive (restrictedMap p B) := by
  intro x hx j
  simp only [restrictedMap,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_apply,
    Pi.smul_apply,smul_eq_mul]
  exact sum_nonneg fun _ _ => mul_nonneg (hx _) (p.h_nn _ _)

lemma restricted_image (p : Pair n r) (B : Finset (Fin r)) (i : Fin n) :
    restrictedMap p B (fun k => p.U i k.val) = partialRow p B i := by
  exact (sum_subtype B (fun _ => Iff.rfl) (fun k => p.U i k • (fun j => p.H j k))).symm

variable [NeZero n] {p : Pair n r} {B : Finset (Fin r)}

theorem overlap_bound (hn : 4 ≤ n) (ho : overlap p B ≤ 1) :
    (n:ℝ) ≤ 5 * (goldenRatio^B.card + goldenRatio^Bᶜ.card) := by
  obtain ⟨f,hf,hh⟩ := one_line p hn ho
  have hs : Fibers.Shifted (restrictedMap p B) (restrictedMap p Bᶜ) f univ := by
    intro i _
    obtain ⟨t,ht⟩ := hh i.rev
    refine ⟨fun k => p.U i.rev k.val,fun k => p.U i.rev k.val,t,
      fun k => p.u_nn _ _,fun k => p.u_nn _ _,?_,?_⟩
    · rw [restricted_image,restricted_image,partial_add]
    rw [restricted_image]
    exact ht
  have he := Fibers.shifted_bound (restricted_positive _ _) (restricted_positive _ _)
    (by omega) hf hs
  simpa only [card_univ,Fintype.card_fin,Fintype.card_coe] using he

lemma golden_shift {a k : ℕ} {c : ℝ} (hck : c^10 ≤ 2^k)
    (ha : 7*a+k ≤ 5*r) : (c * goldenRatio^a)^2 ≤ (2:ℝ)^r := by
  have hp := goldenRatio_pos
  have he : goldenRatio^10 ≤ 2^7 :=
    (pow_le_pow_left₀ hp.le golden_upper _).trans (by norm_num)
  have hu := mul_le_mul hck (pow_le_pow_left₀ (by positivity) he a)
    (by positivity) (by positivity)
  rw [← pow_mul,mul_comm 10 a,pow_mul,← mul_pow,← pow_mul,← pow_add] at hu
  apply le_of_pow_le_pow_left₀ (show 5 ≠ 0 by decide) (by positivity)
  rw [← pow_mul,← pow_mul]
  exact hu.trans (pow_le_pow_right₀ (by norm_num) (by omega))

theorem lower_overlap (hn : 4 ≤ n) (ho : overlap p B ≤ 1)
    (hb : 7*B.card+34 ≤ 5*r) (hc : 7*Bᶜ.card+34 ≤ 5*r) : prediction n ≤ r := by
  let d := max B.card Bᶜ.card
  have hu : (n:ℝ) ≤ 10 * goldenRatio^d := by
    have h₁ := pow_le_pow_right₀ one_lt_goldenRatio.le (show B.card ≤ d from le_max_left _ _)
    have h₂ := pow_le_pow_right₀ one_lt_goldenRatio.le (show Bᶜ.card ≤ d from le_max_right _ _)
    linarith only [overlap_bound hn ho,h₁,h₂]
  have ht : 7*d+34 ≤ 5*r := by unfold d;omega
  have hw := (pow_le_pow_left₀ (by positivity) hu 2).trans (golden_shift (by norm_num) ht)
  exact prediction_of_capacity (by omega) (Nat.mul_le_mul (by omega) (by exact_mod_cast hw))

end RankCompetition.NR01.Transfer
