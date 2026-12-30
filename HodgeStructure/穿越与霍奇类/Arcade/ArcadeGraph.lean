import ArcadeExpand

namespace AbelSurface

def U : Words := [[1,3]]
def V : Words := times (letters [1,5]) (letters [4,8])
def T : Bool → Words
  | false => times (letters [1,9]) (letters [2,10])
  | true => times (letters [3,11]) (letters [4,12])
def W : Words := [[6,8]]
def Z : Words := [[10,11]]
def D : Bool → Words
  | false => [[5,10],[9,6]]
  | true => [[7,12],[11,8]]

def term (i j : Bool) : Words :=
  times (times (times (times (times U V) (T i)) W) Z) (D j)

def order12 : List ℕ := [1,2,3,4,5,6,7,8,9,10,11,12]
def only : List ℕ := [1,3,5,4,9,2,6,8,10,11,7,12]

theorem order_test : reduce only = some (true,order12) := by decide

theorem total (i j : Bool) : (term i j).length = 32 := by
  cases i <;> cases j <;> decide

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
theorem filtered (i j : Bool) :
    (term i j).filter (fun v => (reduce v).isSome) =
      if i then [] else if j then [only] else [] := by
  cases i <;> cases j <;> decide

theorem survivors (i j : Bool) :
    clean (term i j) = if i then [] else if j then [some (true,order12)] else [] := by
  have h : clean (term i j) =
     ((term i j).filter (fun v => (reduce v).isSome)).map reduce := by
    unfold clean keep
    rw [List.filter_map]
    rfl
  rw [h,filtered]
  cases i <;> cases j <;> simp [order_test]

end AbelSurface
