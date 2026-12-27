module

public import RankCompetition.NR01.CapPigment
public import RankCompetition.NR01.CapAcceptance
public import RankCompetition.NR01.CapProtocol

/-!
Match each tested column to its original deletion word and verify the accelerated table calculation.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Odd.Ten.Verify

variable {bs : List Chunk} {p w t d : ℕ} {ns : List ℕ}

theorem fast_stamp (hd : painted ns d) {m q : ℕ} {get : ℕ → ℕ} :
    colorStamp ns.length d m get q = stamp ns m get q := by
  simp only [colorStamp,stamp,distant,exterior,pigment_eq hd]

theorem exact_entries {rs : Records} (hd : painted ns d) (h : validate p bs ns d rs) :
    agreeAll ns (full bs) (see p bs) rs := by
  simpa only [validate,colorAll,fast_stamp hd,agreeAll,agrees] using h

theorem sample_for_member (hb : bs.length ≤ 32) (hw : w ∈ bs.flatMap unpackBlock) :
    ∃ t, t % 32 < bs.length ∧ BitRow bs w t ∧ sample bs t = w := by
  induction bs with
  | nil => simp at hw
  | cons b bs ih =>
    rw [List.length_cons] at hb
    rw [List.flatMap_cons,List.mem_append] at hw
    rcases hw with hw|hw
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hw
      have hh := List.mem_range.mp hi
      refine ⟨32*i,by rw [List.length_cons]; omega,⟨?_,?_⟩,?_⟩
      · unfold full
        rw [lanes_head _ _ _ _ (by omega) hh]
        exact (rail_test _ _).mpr (by omega)
      · intro k hk
        unfold plane
        rw [lanes_head _ _ _ _ (by omega) hh,Nat.testBit_shiftRight,Nat.testBit_mod_two_pow,
          Nat.testBit_shiftRight, Nat.add_comm k,decide_eq_true (show k < 32 by omega),
          Bool.true_and]
      rw [sample,show 32*i%32 = 0 by omega,show 32*i/32 = i by omega]
      rfl
    obtain ⟨t,ht,hd,he⟩ := ih (by omega) hw
    refine ⟨t+1,by rw [List.length_cons];omega,⟨?_,?_⟩,?_⟩
    · unfold full
      rw [lanes_next _ _ _ _ ht (by omega)]
      exact hd.active
    · intro k hk
      unfold plane
      rw [lanes_next _ _ _ _ ht (by omega)]
      exact hd.digits k hk
    rw [sample,show (t+1)%32 = t%32+1 by omega,show (t+1)/32 = t/32 by omega]
    exact he

end RankCompetition.NR01.Odd.Ten.Verify
