module

public import RankCompetition.NR01.TransferSweepTests

/-! The common capacity bound for all fibers of two tests. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Module Real
open scoped Classical

namespace RankCompetition.NR01.Transfer.Fibers
open RankCompetition.NR01.Odd Odd.Gon Odd.Slice

def seats (m : ℕ) :=
  if m ≤ 18 then min (levelLimit m) ⌊goldenRatio^m⌋₊ else ⌊goldenRatio^m⌋₊

lemma seats_floor (m : ℕ) : seats m ≤ ⌊goldenRatio^m⌋₊ := by
  unfold seats
  split
  · exact min_le_right _ _
  exact le_rfl

lemma seats_small (m : ℕ) (hm : m ≤ 18) : seats m ≤ levelLimit m := by
  simp [seats,hm]

lemma seats_bound (I : Type*) [Fintype I] : SpaceBound I (seats (Fintype.card I)) := by
  intro W b
  unfold seats
  split
  · exact le_min (small_space (by assumption) _ _) (golden_space _ _ _)
  exact golden_space _ _ _

lemma seats_pos (m : ℕ) : 1 ≤ seats m := by
  let K : Submodule ℝ (Fin m → ℝ) := ⊥
  have he : Vertex K 0 0 := by
    refine ⟨⟨by simp,fun _ => le_rfl⟩,?_⟩
    exact fun _ hz _ => by simpa [K] using hz
  have ht := seats_bound (Fin m) K 0
  rw [Fintype.card_fin] at ht
  exact (Fintype.card_pos_iff.mpr ⟨⟨_,he⟩⟩).trans_le ht

def allowance (a b : ℕ) := 2 * (seats a + seats b) - 2

lemma allowance_pos (a b : ℕ) : 2 ≤ allowance a b := by
  have := seats_pos a
  have := seats_pos b
  unfold allowance
  omega

lemma allowance_golden (a b : ℕ) :
    (allowance a b : ℝ) ≤ 4 * goldenRatio^(max a b) := by
  have hp := goldenRatio_pos
  have h₁ := (Nat.cast_le.mpr (seats_floor a)).trans
    ((Nat.floor_le (by positivity)).trans (pow_le_pow_right₀ one_lt_goldenRatio.le (le_max_left a b)))
  have h₂ := (Nat.cast_le.mpr (seats_floor b)).trans
    ((Nat.floor_le (by positivity)).trans (pow_le_pow_right₀ one_lt_goldenRatio.le (le_max_right a b)))
  have he : (allowance a b : ℝ) ≤ 2 * ((seats a : ℝ) + seats b) := by
    exact_mod_cast (show allowance a b ≤ 2 * (seats a + seats b) from Nat.sub_le _ _)
  linarith

lemma allowance_capacity {a b : ℕ} (ha : 3*a ≤ 2*(a+b)) (hb : 3*b ≤ 2*(a+b))
    (hr : 7 ≤ a+b) :
    8*(allowance a b)^2 ≤ (8+(a+b)%2)*2^(a+b) := by
  by_cases h : a+b ≤ 27
  · have ht := check_limits ⟨a,by omega⟩ ⟨b,by omega⟩ ha hb hr h
    have hu : allowance a b ≤ 2*(levelLimit a+levelLimit b)-2 := by
      have := seats_small a (by omega)
      have := seats_small b (by omega)
      unfold allowance
      omega
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu _)).trans ht
  apply third_capacity (by omega) ha hb
  have := seats_floor a
  have := seats_floor b
  have := seats_pos a
  unfold allowance
  omega

variable {n r : ℕ} [NeZero n] {p : Pair n r} {B : Finset (Fin r)} {W : Finset (Fin n)}

theorem on_line (hn : 4 ≤ n) (hl : Lines (partialRow p B) W) :
    W.card ≤ allowance B.card Bᶜ.card := by
  by_cases hw : 2 ≤ W.card
  case neg => exact (lt_of_not_ge hw).le.trans (allowance_pos _ _)
  obtain ⟨f,hf,hh⟩ := hl
  have hs : Shifted (restrictedMap p B) (restrictedMap p Bᶜ) f (W.image Fin.rev) := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    obtain ⟨t,ht⟩ := hh j hj
    refine ⟨fun k => p.U j k.val,fun k => p.U j k.val,t,
      fun k => p.u_nn _ _,fun k => p.u_nn _ _,?_,?_⟩
    · rw [restricted_image,restricted_image,partial_add,Fin.rev_rev]
    rw [restricted_image]
    exact ht
  have he : (W.image Fin.rev).card = W.card := card_image_of_injective _ Fin.rev_injective
  have hu := shifted_two (restricted_positive _ _) (restricted_positive _ _)
    (by omega) hf hs (he.symm ▸ hw) (seats_bound _) (seats_bound _)
  rw [he,Fintype.card_coe,Fintype.card_coe] at hu
  exact Nat.le_sub_of_add_le hu

end RankCompetition.NR01.Transfer.Fibers
