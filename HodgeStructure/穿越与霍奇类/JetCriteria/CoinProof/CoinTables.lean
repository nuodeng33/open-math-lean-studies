import CoinFamily
open CoinWord CoinRule CoinFamily
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
namespace CoinTables

def ts35 : List Triple := [⟨33,1,1⟩,⟨31,1,3⟩,⟨8,28,34⟩,⟨34,10,26⟩]

def rs35 : List Row :=
  [⟨7,[0,0,0,100]⟩,
   ⟨2,[-1,0,0,1]⟩,
   ⟨5,[-1,0,-1,0]⟩,
   ⟨1,[2,1,1,0]⟩,
   ⟨5,[0,100,0,1]⟩,
   ⟨7,[100,0,1,-1]⟩,
   ⟨2,[0,2,1,0]⟩,
   ⟨5,[1,-1,-1,0]⟩,
   ⟨10,[0,0,100,0]⟩]

theorem pass35 :
    package 35 [1,6] ts35 rs35 [0,1,2,3] [7,5,10,7] 1050 = true := by
  decide +kernel

theorem blocked35 :
    (balanced 35 (word ts35)=true ∧ ¬ Made 35 (word ts35)) ∧
    valid 35 ts35 rs35 [0,1,2,3] [7,5,10,7] 1050=true ∧
    35*([7,5,10,7] : List Nat).sum < gcdTotal 35 ts35 rs35 := data pass35

def ts44 : List Triple := [⟨1,2,41⟩,⟨1,6,37⟩,⟨13,33,42⟩,⟨17,28,43⟩]

def rs44 : List Row :=
  [⟨11,[0,0,0,100]⟩,
   ⟨12,[0,0,100,0]⟩,
   ⟨2,[0,1,0,-1]⟩,
   ⟨9,[1,0,0,-1]⟩,
   ⟨3,[1,0,2,1]⟩,
   ⟨12,[100,0,-1,0]⟩,
   ⟨4,[-1,0,1,2]⟩,
   ⟨2,[-2,100,0,0]⟩,
   ⟨2,[-2,-1,1,0]⟩]

theorem pass44 :
    package 44 [11] ts44 rs44 [1,0,2,3] [12,2,12,11] 1672 = true := by
  decide +kernel

theorem blocked44 :
    (balanced 44 (word ts44)=true ∧ ¬ Made 44 (word ts44)) ∧
    valid 44 ts44 rs44 [1,0,2,3] [12,2,12,11] 1672=true ∧
    44*([12,2,12,11] : List Nat).sum < gcdTotal 44 ts44 rs44 := data pass44

def ts51 : List Triple := [⟨1,1,49⟩,⟨10,13,28⟩,⟨18,34,50⟩,⟨22,37,43⟩]

def rs51 : List Row :=
  [⟨17,[0,0,1,0]⟩,
   ⟨24,[0,0,100,0]⟩,
   ⟨1,[0,-3,1,0]⟩,
   ⟨12,[1,0,-1,0]⟩,
   ⟨12,[100,0,-1,0]⟩,
   ⟨3,[-1,1,0,-1]⟩,
   ⟨3,[-1,100,1,1]⟩,
   ⟨3,[-2,0,1,100]⟩]

theorem pass51 :
    package 51 [17] ts51 rs51 [2,0,3,1] [12,3,24,3] 2193 = true := by
  decide +kernel

theorem blocked51 :
    (balanced 51 (word ts51)=true ∧ ¬ Made 51 (word ts51)) ∧
    valid 51 ts51 rs51 [2,0,3,1] [12,3,24,3] 2193=true ∧
    51*([12,3,24,3] : List Nat).sum < gcdTotal 51 ts51 rs51 := data pass51

def ts52 : List Triple := [⟨1,5,46⟩,⟨6,13,33⟩,⟨17,41,46⟩,⟨29,36,39⟩]

def rs52 : List Row :=
  [⟨24,[0,0,0,100]⟩,
   ⟨9,[0,1,1,1]⟩,
   ⟨9,[0,1,-1,0]⟩,
   ⟨24,[0,100,0,-1]⟩,
   ⟨9,[1,-1,100,1]⟩,
   ⟨4,[100,0,0,0]⟩,
   ⟨5,[100,-3,0,0]⟩,
   ⟨3,[-1,0,0,2]⟩,
   ⟨6,[-1,1,0,0]⟩]

theorem pass52 :
    package 52 [11,15] ts52 rs52 [1,2,0,3] [9,24,9,24] 3480 = true := by
  decide +kernel

theorem blocked52 :
    (balanced 52 (word ts52)=true ∧ ¬ Made 52 (word ts52)) ∧
    valid 52 ts52 rs52 [1,2,0,3] [9,24,9,24] 3480=true ∧
    52*([9,24,9,24] : List Nat).sum < gcdTotal 52 ts52 rs52 := data pass52

def ts114 : List Triple := [⟨5,1,108⟩,⟨25,57,32⟩,⟨39,109,80⟩,⟨43,82,103⟩]

def rs114 : List Row :=
  [⟨21,[0,0,100,1]⟩,
   ⟨20,[0,1,-2,1]⟩,
   ⟨24,[0,3,1,0]⟩,
   ⟨92,[0,100,0,0]⟩,
   ⟨57,[0,-1,0,100]⟩,
   ⟨16,[0,-1,1,1]⟩,
   ⟨19,[1,0,100,0]⟩,
   ⟨19,[100,-1,0,-3]⟩,
   ⟨19,[-1,0,0,0]⟩]

theorem pass114 :
    package 114 [13,25,32,35,41,44] ts114 rs114 [1,3,0,2] [19,92,40,57] 23826 = true := by
  decide +kernel

theorem blocked114 :
    (balanced 114 (word ts114)=true ∧ ¬ Made 114 (word ts114)) ∧
    valid 114 ts114 rs114 [1,3,0,2] [19,92,40,57] 23826=true ∧
    114*([19,92,40,57] : List Nat).sum < gcdTotal 114 ts114 rs114 := data pass114

end CoinTables
