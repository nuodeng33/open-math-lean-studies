module

public import RankCompetition.NR01.TransferNineEventsBits
public import RankCompetition.NR01.TransferNineEventsCheck

/-! Each bit position represents one of the two orders of\na certified cut. The value 512 marks an unused bit and\nfails the containment test on all nine-bit masks. -/

@[expose] public section
set_option autoImplicit false
open Finset

namespace RankCompetition.NR01.Odd.Nine

namespace CutOps

variable {p : Fin 276} {t : ℕ}

lemma flag_bits (p : Fin 276) (ht : t < 96) :
    (word p.val % 2^192).testBit t = decide (t < cutCount p.val) ∧
    (word p.val % 2^192).testBit (t+96) = decide (t < cutCount p.val) := by
  have he : word p.val % 2^192 = flags (cutCount p.val) :=
    beq_iff_eq.mp (Bool.and_eq_true_iff.mp (correct p)).1
  have hc := cutCount_le p
  rw [he]
  simp [flags,show ¬ t ≥ 96 by omega,show ¬ t+96 < cutCount p.val by omega]

lemma columns (p : Fin 276) (hc : t < cutCount p.val) :
    ∀ j < 9, (word p.val >>> (192*(j+1))).testBit t = (cutAt p.val t).1.testBit j ∧
      (word p.val >>> (192*(j+1))).testBit (t+96) = (cutAt p.val t).2.testBit j := by
  intro j hj
  have hs := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (correct p)).2 _ (List.mem_range.mpr hc)
  have hh := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hs _ (List.mem_range.mpr hj))
  exact ⟨beq_iff_eq.mp hh.1,beq_iff_eq.mp hh.2⟩

lemma pair_event (p : Fin 276) (ht : t < 96) :
    ∃ A B, ((A,B) ∈ cuts p.val ∨ A = 512 ∧ B = 512) ∧
      ∀ x : ℕ, x < 512 →
        ((firstBits p.val x).testBit t = true ↔ A &&& x = A) ∧
        ((firstBits p.val x).testBit (t+96) = true ↔ B &&& x = B) := by
  obtain ⟨h₁,h₂⟩ := flag_bits p ht
  by_cases hc : t < cutCount p.val
  · rw [decide_eq_true hc] at h₁ h₂
    have hm : cutAt p.val t ∈ cuts p.val := List.mem_map_of_mem (List.mem_range.mpr hc)
    refine ⟨(cutAt p.val t).1,(cutAt p.val t).2,Or.inl hm,fun x _ => ?_⟩
    exact ⟨hit (by omega) (Nat.mod_lt _ (by decide)) h₁ (fun j hj => (columns p hc j hj).1),
      hit (by omega) (Nat.mod_lt _ (by decide)) h₂ (fun j hj => (columns p hc j hj).2)⟩
  rw [decide_eq_false hc] at h₁ h₂
  exact ⟨512,512,Or.inr ⟨rfl,rfl⟩,fun _ hx => ⟨absent h₁ hx,absent h₂ hx⟩⟩

end CutOps

theorem event_bits (p : Fin 276) (t : ℕ) :
    ∃ A B, ((A,B) ∈ cuts p.val ∨ (B,A) ∈ cuts p.val ∨ A = 512 ∧ B = 512) ∧
      ∀ x : ℕ, x < 512 →
        ((firstBits p.val x).testBit t = true ↔ A &&& x = A) ∧
        ((lastBits p.val x).testBit t = true ↔ B &&& x = B) := by
  by_cases ht : t < 96
  · obtain ⟨A,B,h,hx⟩ := CutOps.pair_event p ht
    refine ⟨A,B,h.imp_right Or.inr,fun x h' => ?_⟩
    rw [(CutOps.swap_bits p.val x t ht).1]
    exact hx x h'
  by_cases hu : t < 192
  · have ht' : t-96 < 96 := by omega
    obtain ⟨A,B,h,hx⟩ := CutOps.pair_event p ht'
    refine ⟨B,A,Or.inr (h.imp_right And.symm),fun x h' => ?_⟩
    have hs := (CutOps.swap_bits p.val x (t-96) ht').2
    have he := hx x h'
    rw [show t-96+96 = t by omega] at hs he
    rw [hs]
    exact he.symm
  refine ⟨512,512,Or.inr (Or.inr ⟨rfl,rfl⟩),fun x hx => ?_⟩
  have hh : 2^192 ≤ (2:ℕ)^t := Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.testBit_lt_two_pow ((firstBits_lt _ _).trans_le hh),
    Nat.testBit_lt_two_pow ((lastBits_lt _ _).trans_le hh)]
  exact ⟨iff_of_false Bool.false_ne_true (CutOps.outside hx),
    iff_of_false Bool.false_ne_true (CutOps.outside hx)⟩

end RankCompetition.NR01.Odd.Nine
