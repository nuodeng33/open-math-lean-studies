module
public import Ch6Upper.Ch6SevenFlagSnapshots

@[expose] public section

namespace MF25.SevenFlag
open Finset
set_option maxRecDepth 20000

theorem snap0_eq : lStates 0 = snap0 := rfl

def step0_0_out : List LState := [⟨[0,1,2],[(1,1,2)],0⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
theorem step0_0_eq : snap0_0.flatMap lNext = step0_0_out := rfl

theorem step0_join : (step0_0_out) = snap1 := rfl

theorem step0_all_eq : snap0.flatMap lNext = snap1 := by
  simp only [snap0, step0_0_eq]; exact step0_join

theorem snap1_eq : lStates 1 = snap1 :=
  (congrArg (fun l : List LState => l.flatMap lNext) snap0_eq).trans step0_all_eq

def step1_0_out : List LState := [⟨[0,1,2,3],[(1,1,2),(2,1,3)],2⟩,⟨[0,1,2,4],[(1,1,2),(2,2,4)],1⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
theorem step1_0_eq : snap1_0.flatMap lNext = step1_0_out := rfl

theorem step1_join : (step1_0_out) = snap2 := rfl

theorem step1_all_eq : snap1.flatMap lNext = snap2 := by
  simp only [snap1, step1_0_eq]; exact step1_join

theorem snap2_eq : lStates 2 = snap2 :=
  (congrArg (fun l : List LState => l.flatMap lNext) snap1_eq).trans step1_all_eq

def step2_0_out : List LState := [⟨[0,1,2,3,4],[(1,1,2),(2,1,3),(2,2,4)],6⟩,⟨[0,1,2,3,4],[(1,1,2),(2,1,3),(3,1,4)],6⟩,⟨[0,1,2,3,5],[(1,1,2),(2,1,3),(3,2,5)],5⟩,⟨[0,1,2,3,6],[(1,1,2),(2,1,3),(3,3,6)],4⟩,⟨[0,1,2,3,4],[(1,1,2),(2,2,4),(2,1,3)],5⟩,⟨[0,1,2,3,4],[(1,1,2),(2,2,4),(2,2,3)],5⟩,⟨[0,1,2,4,5],[(1,1,2),(2,2,4),(4,1,5)],4⟩,⟨[0,1,2,4,6],[(1,1,2),(2,2,4),(4,2,6)],3⟩,⟨[0,1,2,4,8],[(1,1,2),(2,2,4),(4,4,8)],2⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
theorem step2_0_eq : snap2_0.flatMap lNext = step2_0_out := rfl

theorem step2_join : (step2_0_out) = snap3 := rfl

theorem step2_all_eq : snap2.flatMap lNext = snap3 := by
  simp only [snap2, step2_0_eq]; exact step2_join

theorem snap3_eq : lStates 3 = snap3 :=
  (congrArg (fun l : List LState => l.flatMap lNext) snap2_eq).trans step2_all_eq

def step3_0_out : List LState := [⟨[0,1,2,3,5,10],[(1,1,2),(2,1,3),(3,2,5),(5,5,10)],6⟩,⟨[0,1,2,3,6,8],[(1,1,2),(2,1,3),(3,3,6),(6,2,8)],7⟩,⟨[0,1,2,3,6,9],[(1,1,2),(2,1,3),(3,3,6),(6,3,9)],6⟩,⟨[0,1,2,3,6,12],[(1,1,2),(2,1,3),(3,3,6),(6,6,12)],4⟩,⟨[0,1,2,4,5,8],[(1,1,2),(2,2,4),(4,1,5),(4,4,8)],7⟩,⟨[0,1,2,4,5,9],[(1,1,2),(2,2,4),(4,1,5),(5,4,9)],6⟩,⟨[0,1,2,4,5,10],[(1,1,2),(2,2,4),(4,1,5),(5,5,10)],5⟩,⟨[0,1,2,4,6,8],[(1,1,2),(2,2,4),(4,2,6),(4,4,8)],6⟩,⟨[0,1,2,4,6,7],[(1,1,2),(2,2,4),(4,2,6),(6,1,7)],7⟩,⟨[0,1,2,4,6,8],[(1,1,2),(2,2,4),(4,2,6),(6,2,8)],6⟩,⟨[0,1,2,4,6,10],[(1,1,2),(2,2,4),(4,2,6),(6,4,10)],4⟩,⟨[0,1,2,4,6,12],[(1,1,2),(2,2,4),(4,2,6),(6,6,12)],3⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
theorem step3_0_eq : snap3_0.flatMap lNext = step3_0_out := rfl

def step3_1_out : List LState := [⟨[0,1,2,4,5,8],[(1,1,2),(2,2,4),(4,4,8),(4,1,5)],7⟩,⟨[0,1,2,4,6,8],[(1,1,2),(2,2,4),(4,4,8),(4,2,6)],6⟩,⟨[0,1,2,4,5,8],[(1,1,2),(2,2,4),(4,4,8),(4,4,5)],7⟩,⟨[0,1,2,4,6,8],[(1,1,2),(2,2,4),(4,4,8),(4,4,6)],6⟩,⟨[0,1,2,4,8,9],[(1,1,2),(2,2,4),(4,4,8),(8,1,9)],5⟩,⟨[0,1,2,4,8,10],[(1,1,2),(2,2,4),(4,4,8),(8,2,10)],4⟩,⟨[0,1,2,4,8,12],[(1,1,2),(2,2,4),(4,4,8),(8,4,12)],3⟩,⟨[0,1,2,4,8,16],[(1,1,2),(2,2,4),(4,4,8),(8,8,16)],2⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
theorem step3_1_eq : snap3_1.flatMap lNext = step3_1_out := rfl

theorem step3_join : (step3_0_out ++ step3_1_out) = snap4 := rfl

theorem step3_all_eq : snap3.flatMap lNext = snap4 := by
  simp only [snap3, List.flatMap_append, step3_0_eq, step3_1_eq]; exact step3_join

theorem snap4_eq : lStates 4 = snap4 :=
  (congrArg (fun l : List LState => l.flatMap lNext) snap3_eq).trans step3_all_eq

end MF25.SevenFlag
