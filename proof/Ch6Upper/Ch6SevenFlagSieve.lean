module
public import Ch6Upper.Ch6SevenFlagTerminalPart5

@[expose] public section

namespace MF25.SevenFlag
open Finset
set_option maxRecDepth 20000

theorem visited_count : (List.range 8).map (fun n => (states n).length) =
    [1,1,2,9,20,69,208,475] := by
  rw [show List.range 8 = [0,1,2,3,4,5,6,7] from rfl]
  simp only [List.map_cons, List.map_nil, states, List.length_map,
    snap0_eq, snap1_eq, snap2_eq, snap3_eq, snap4_eq, snap5_eq, snap6_eq, snap7_eq] ; rfl

theorem survivor_list : survivors = [(44,onlyPath,6)] := by
  change lSurvivorsOf (lStates 7) = _
  calc
    lSurvivorsOf (lStates 7) = lSurvivorsOf snap7 := congrArg lSurvivorsOf snap7_eq
    _ = _ := by
      simp only [snap7, lSurvivorsOf_append, survivor7_0_eq, survivor7_1_eq, survivor7_2_eq, survivor7_3_eq, survivor7_4_eq, survivor7_5_eq, survivor7_6_eq, survivor7_7_eq, survivor7_8_eq, survivor7_9_eq, survivor7_10_eq, survivor7_11_eq, survivor7_12_eq, survivor7_13_eq, survivor7_14_eq, survivor7_15_eq, survivor7_16_eq, survivor7_17_eq, survivor7_18_eq, survivor7_19_eq, survivor7_20_eq, survivor7_21_eq, survivor7_22_eq, survivor7_23_eq, survivor7_24_eq, survivor7_25_eq, survivor7_26_eq, survivor7_27_eq, survivor7_28_eq, survivor7_29_eq, survivor7_30_eq, survivor7_31_eq, survivor7_32_eq, survivor7_33_eq, survivor7_34_eq, survivor7_35_eq, survivor7_36_eq, survivor7_37_eq, survivor7_38_eq, survivor7_39_eq, survivor7_40_eq, survivor7_41_eq, survivor7_42_eq, survivor7_43_eq, survivor7_44_eq, survivor7_45_eq, survivor7_46_eq, survivor7_47_eq, survivor7_48_eq, survivor7_49_eq, survivor7_50_eq, survivor7_51_eq, survivor7_52_eq, survivor7_53_eq, survivor7_54_eq, survivor7_55_eq, survivor7_56_eq, survivor7_57_eq, survivor7_58_eq, survivor7_59_eq] ; rfl

theorem states2_sum_ge_8 {s : State} (hs : s ∈ states 2) {a b : ℕ}
    (ha : a ∈ s.old) (hb : b ∈ s.old) (ht : 8 ≤ a + b) :
    s.old = {0, 1, 2, 4} ∧ a = 4 ∧ b = 4 := by
  have hcheck : (lStates 2).all (fun ls =>
      ls.old.all fun a => ls.old.all fun b =>
        !(Nat.ble 8 (a + b)) || ((ls.old == [0, 1, 2, 4]) && (a == 4) && (b == 4))) = true := by
    rw [snap2_eq] ; rfl
  simp only [states, List.mem_map] at hs
  rcases hs with ⟨ls, hls, rfl⟩
  have h1 := List.all_eq_true.mp hcheck ls hls
  have h2 := List.all_eq_true.mp h1 a (List.mem_toFinset.mp ha)
  have h3 := List.all_eq_true.mp h2 b (List.mem_toFinset.mp hb)
  simp only [Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_true, beq_iff_eq] at h3
  rcases h3 with hnot | ⟨⟨hold, rfl⟩, rfl⟩
  · have hble : Nat.ble 8 (a + b) = true := Nat.ble_eq.mpr ht
    rw [hble] at hnot; exact absurd hnot (by decide)
  · refine ⟨?_, rfl, rfl⟩
    simp [toState, hold]

theorem states4_exceptional_path {s : State} (hs : s ∈ states 4)
    (hD : s.old = {0, 1, 2, 4, 8, 16}) :
    s.path = [(1, 1, 2), (2, 2, 4), (4, 4, 8), (8, 8, 16)] := by
  have hcheck : (lStates 4).all (fun ls =>
      !(ls.old == [0, 1, 2, 4, 8, 16]) ||
        (ls.path == [(1, 1, 2), (2, 2, 4), (4, 4, 8), (8, 8, 16)])) = true := by
    rw [snap4_eq] ; rfl
  simp only [states, List.mem_map] at hs
  rcases hs with ⟨ls, hls, rfl⟩
  have hp := lStates_pairwise 4 ls hls
  have hold : ls.old = [0, 1, 2, 4, 8, 16] := by
    apply eq_list_of_pairwise hp (by decide)
    simpa [toState] using hD
  have h1 := List.all_eq_true.mp hcheck ls hls
  simp only [hold, beq_self_eq_true, Bool.not_true, Bool.false_or, beq_iff_eq] at h1
  exact h1

theorem choice_mem {D : Finset ℕ} {a b z : ℕ}
    (h : (a+b∉D ∧ z=a+b) ∨ (a+b∈D ∧ 0<z ∧ z<a+b ∧ z∉D)) :
    z∈choices D a b := by
  rcases h with ⟨hn,rfl⟩ | ⟨hm,hz,hlt,hnot⟩
  · simp [choices,hn]
  · simp [choices,hm,hz,hlt,hnot]

theorem state_push {n : ℕ} {s : State} (hs : s∈states n)
    {a b z : ℕ} (ha : a∈s.old) (hb : b∈s.old)
    (hc : z∈choices s.old a b) (hallowed : allowed s a b z) :
    addEdge s a b z ∈ states (n+1) := by
  simp only [states, List.mem_map] at hs ⊢
  rcases hs with ⟨ls, hls, rfl⟩
  have hp := lStates_pairwise n ls hls
  rcases hallowed with ⟨ha0, hb0, hba, hrep, hloss⟩
  refine ⟨⟨lInsert z ls.old, ls.path ++ [(a, b, z)], ls.loss + lGateLoss ls.old a b z⟩, ?_, ?_⟩
  · simp only [lStates, List.mem_flatMap]
    refine ⟨ls, hls, ?_⟩
    unfold lNext
    rw [List.mem_flatMap]
    refine ⟨a, List.mem_toFinset.mp ha, ?_⟩
    have ha0' : (a == 0) = false := beq_false_of_ne (Nat.ne_of_gt ha0)
    simp only [ha0', Bool.false_eq_true, ite_false]
    rw [List.mem_flatMap]
    refine ⟨b, List.mem_toFinset.mp hb, ?_⟩
    have hb0' : (b == 0 || Nat.blt a b) = false := by
      have h1 : (b == 0) = false := beq_false_of_ne (Nat.ne_of_gt hb0)
      have h2 : Nat.blt a b = false := by
        cases h : Nat.blt a b
        · rfl
        · have := Nat.blt_eq.mp h; omega
      simp [h1, h2]
    simp only [hb0', Bool.false_eq_true, ite_false]
    rw [List.mem_filterMap]
    refine ⟨z, by rwa [lChoices_eq], ?_⟩
    have hrep' : lRepeatOK ls a b z = true := (lRepeatOK_eq ls a b z).mpr hrep
    have hloss' : Nat.ble (ls.loss + lGateLoss ls.old a b z) 7 = true := by
      rw [Nat.ble_eq, lGateLoss_eq hp]; exact hloss
    simp [hrep', hloss']
  · unfold toState addEdge
    simp [lInsert_toFinset, lGateLoss_eq hp]

/-- The finite terminal calculation itself, with the actual accumulated
loss and high readout rows.  No assumption of an exhaustive algebraic
model is hidden here: the geometric necessity bridge is separate. -/
theorem only_survivor {s : State} {r : ℕ} (hs : s∈states 7) (hr : r∈s.old)
    (hc : 43≤r) (hbudget : r+s.loss+high s.old r≤50) :
    r=44 ∧ s.path=onlyPath ∧ s.loss=6 := by
  simp only [states, List.mem_map] at hs
  rcases hs with ⟨ls, hls, rfl⟩
  have hp := lStates_pairwise 7 ls hls
  have hnd := pairwise_nodup hp
  have he : (r, ls.path, ls.loss) ∈ survivors := by
    unfold survivors lSurvivorsOf
    rw [List.mem_flatMap]
    refine ⟨ls, hls, ?_⟩
    rw [List.mem_filterMap]
    refine ⟨r, List.mem_toFinset.mp hr, ?_⟩
    have hterm : lTerminal ls r = true := by
      unfold lTerminal
      simp only [Bool.and_eq_true, Nat.ble_eq, lHigh_eq hnd]
      exact ⟨hc, hbudget⟩
    simp [hterm]
  rw [survivor_list] at he
  simpa [toState] using he

end MF25.SevenFlag
