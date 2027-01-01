import CoinFamily
open CoinWord CoinRule CoinFamily
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
namespace CoinSmall

theorem pass12 : test 12 [3] [1,4,9,10]=true := by
  decide +kernel

theorem blocked12 : balanced 12 [1,4,9,10]=true ∧ ¬ Made 12 [1,4,9,10] :=
  excluded pass12

theorem pass15 : test 15 [5] [1,6,10,13]=true := by
  decide +kernel

theorem blocked15 : balanced 15 [1,6,10,13]=true ∧ ¬ Made 15 [1,6,10,13] :=
  excluded pass15

theorem pass20 : test 20 [3,7] [1,4,17,18]=true := by
  decide +kernel

theorem blocked20 : balanced 20 [1,4,17,18]=true ∧ ¬ Made 20 [1,4,17,18] :=
  excluded pass20

theorem pass21 : test 21 [2,5] [1,4,18,19]=true := by
  decide +kernel

theorem blocked21 : balanced 21 [1,4,18,19]=true ∧ ¬ Made 21 [1,4,18,19] :=
  excluded pass21

theorem pass28 : test 28 [7] [1,9,21,25]=true := by
  decide +kernel

theorem blocked28 : balanced 28 [1,9,21,25]=true ∧ ¬ Made 28 [1,9,21,25] :=
  excluded pass28

theorem pass66 : test 66 [22] [1,25,44,62]=true := by
  decide +kernel

theorem blocked66 : balanced 66 [1,25,44,62]=true ∧ ¬ Made 66 [1,25,44,62] :=
  excluded pass66

theorem pass78 : test 78 [5,10,16,23,29,31] [14,32,37,73]=true := by
  decide +kernel

theorem blocked78 : balanced 78 [14,32,37,73]=true ∧ ¬ Made 78 [14,32,37,73] :=
  excluded pass78

theorem pass110 : test 110 [17,19,27,28,38,41] [1,31,81,91,71,55]=true := by
  decide +kernel

theorem blocked110 : balanced 110 [1,31,81,91,71,55]=true ∧ ¬ Made 110 [1,31,81,91,71,55] :=
  excluded pass110

def sameSigned (m : Nat) (w v : List Nat) : Bool :=
  (List.range m).all fun i => w.count i + v.count (m-i) == w.count (m-i) + v.count i

theorem short33 :
    sameSigned 66 ([1,4,16,22,25,31].map (fun x => 2*x))
      ([1,25,44,62] ++ spread 66 2 8 ++ [33] ++ spread 66 2 32 ++ [33]) = true := by
  decide +kernel

theorem short39 :
    sameSigned 78 ([1,7,16,22,34,37].map (fun x => 2*x))
      ([14,32,37,73] ++ spread 78 2 2 ++ [39] ++ spread 78 2 5 ++ [39]) = true := by
  decide +kernel

end CoinSmall
