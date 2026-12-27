module

public import RankCompetition.NR01.GaleTenLPMap
public import RankCompetition.NR01.GaleTenLPBound
public import RankCompetition.NR01.TransferTenCandidates

/-!
# Identification of every cut and of the two address formats
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Odd.Ten.Verify.Triples

open Nine (code code_lt)
open Forty.Check (mass_code)
set_option maxHeartbeats 1200000

variable {p w t j d x a m : ℕ} {sh : Chunk}

theorem cutAt_left (b c : Chunk) (hi : j < b.1) : cutAt (merge b c) j = cutAt b j := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [cutAt,merge,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,
    Nat.shiftLeft_eq (1:ℕ),one_mul,Nat.testBit_or,Nat.testBit_shiftLeft]
  by_cases h : i < 32
  · simp [h,show 32*j+i < 32*b.1 by omega,show ¬ 32*b.1 ≤ 32*j+i by omega]
  simp [h]

theorem cutAt_right (b c : Chunk) (i : ℕ) :
    cutAt (merge b c) (b.1+i) = cutAt c i := by
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [cutAt,merge,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,
    Nat.shiftLeft_eq (1:ℕ),one_mul,Nat.testBit_or,Nat.testBit_shiftLeft]
  simp [show ¬ 32*(b.1+i)+k < 32*b.1 by omega,show 32*b.1 ≤ 32*(b.1+i)+k by omega,
    show 32*(b.1+i)+k-32*b.1 = 32*i+k by omega]

theorem contains_word {bs : List Chunk} (hw : w ∈ bs.flatMap unpackBlock) :
    ∃ j < (sheet bs).1, w = cutAt (sheet bs) j := by
  induction bs with
  | nil => simp at hw
  | cons b bs ih =>
    change ∃ j < (merge b (sheet bs)).1, w = cutAt (merge b (sheet bs)) j
    rw [List.flatMap_cons,List.mem_append] at hw
    rcases hw with hw|hw
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hw
      have hl := List.mem_range.mp hi
      exact ⟨i,hl.trans_le (Nat.le_add_right _ _),(cutAt_left _ _ hl).symm⟩
    obtain ⟨i,hi,rfl⟩ := ih hw
    exact ⟨b.1+i,Nat.add_lt_add_left hi _,(cutAt_right _ _ _).symm⟩

theorem row_of_field (hj : j < sh.1) :
    BitRow [sh] (cutAt sh j) (32*j) := by
  constructor
  · unfold full
    rw [lanes_head _ _ _ _ (by decide) hj]
    apply (rail_test _ _).mpr
    omega
  intro k hk
  rw [plane,lanes_head _ _ _ _ (by decide) hj,Nat.testBit_shiftRight,cutAt,
    Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,Nat.add_comm k,decide_eq_true (show k < 32 by omega),Bool.true_and]

private theorem plane_bit (h : hit t (full [sh])) (k : ℕ) :
    (plane [sh] k).testBit t = (sh.2 >>> k).testBit t := by
  have hh : (rail sh.1).testBit t = true := by simpa [hit,full,lanes] using h
  simp [plane,lanes,hh]

private theorem pair_bit {i r k : ℕ}
    (hs : containing p r = [i,k]) (hne : core p i ≠ core p k) (ht : hit t (full [sh])) :
    hit t (boundary p [sh] r) ↔
      ((sh.2 >>> i).testBit t ^^ (sh.2 >>> k).testBit t) = true := by
  have he (i : ℕ) := (plane_bit ht i).symm
  rw [he i,he k]
  have h1 : (core p i != core p k) = true := bne_iff_ne.mpr hne
  have h2 : (core p k != core p i) = true := bne_iff_ne.mpr hne.symm
  have self (x : ℕ) : (x != x) = false := by simp
  simp only [boundary,hs,anyBit,List.foldr_cons,List.foldr_nil,List.filter_cons,self,
    Bool.false_eq_true,ite_false,h1,h2,ite_true,List.filter_nil,allBit]
  unfold hit at *
  simp only [minus,Nat.testBit_or,Nat.testBit_and,Nat.testBit_xor,ht]
  cases (plane [sh] i).testBit t <;> cases (plane [sh] k).testBit t <;> simp

private theorem correct (h : correctAt p x a) (ht : hit t (full [sh])) (hm : hit t m) :
    hit t (lights m sh.2 a) ↔ hit t (see p [sh] x) := by
  rw [correctAt] at h
  rw [see]
  by_cases hx : x < 512
  · rw [ite_eq_left hx] at h ⊢
    rw [originals]
    by_cases ha : a = 0
    · rw [ite_eq_left ha,beq_iff_eq] at h
      simp [lights,h,ha,anyBit]
    rw [ite_eq_right ha,Bool.and_eq_true,beq_iff_eq,beq_iff_eq] at h
    rw [h.2,lights,ite_eq_right ha,ite_eq_left h.1]
    change hit _ _ ↔ hit t (minus (full [sh]) (plane [sh] (a%32)) ||| 0)
    rw [Nat.or_zero,hit_minus ht,hit_both,and_iff_left hm]
    simp only [hit,Nat.testBit_xor,plane_bit ht]
    rw [show m.testBit t = true from hm]
    cases (sh.2 >>> (a%32)).testBit t <;> decide
  rw [ite_eq_right hx] at h ⊢
  by_cases ha : a = 0
  · rw [ite_eq_left ha,beq_iff_eq] at h
    simp [lights,boundary,h,ha,anyBit]
  rw [ite_eq_right ha,Bool.and_eq_true,Bool.and_eq_true,bne_iff_ne,beq_iff_eq,bne_iff_ne] at h
  rw [lights,ite_eq_right ha,ite_eq_right h.1.1,hit_both,and_iff_left hm,
    pair_bit h.1.2 h.2 ht,hit,Nat.testBit_xor]

theorem faithful (hj : j < sh.1) (h : relevant p d) :
    Represents (grab (dots sh.1) sh.2 d) (32*j) (maskSets p (cutAt sh j)) := by
  intro X hx
  have ho := List.all_eq_true.mp h (code X) (List.mem_range.mpr (code_lt X))
  have hq : correctAt p (code X) (steer d (code X)) := by simpa [mass_code,hx] using ho
  rw [grab,correct hq (row_of_field hj).active (dot_lit hj)]
  exact see_iff (row_of_field hj) _ hx

end RankCompetition.NR01.Odd.Ten.Verify.Triples
