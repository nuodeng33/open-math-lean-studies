import ArcadePolar
namespace AbelSurface

-- Ordered six tests e, u, v, z, w, f and the same list with e and f exchanged.
def sixA : Bool → Words
  | false => [[1,2]]
  | true => [[3,4]]

def sixB : Words := [[5,7]]
def sixC : Words := [[9,12]]
def sixD : Words := times (letters [2,6]) (letters [3,7])
def sixE : Words := times (letters [2,10]) (letters [4,12])

def sixF : Bool → Words
  | false => times (letters [7,11]) (letters [8,12])
  | true => times (letters [5,9]) (letters [6,10])

def six (i : Bool) : Words :=
  times (times (times (times (times (sixA i) sixB) sixC) sixD) sixE) (sixF i)

def oneSix : List ℕ := [1,2,5,7,9,12,6,3,10,4,11,8]

theorem sign_six : reduce oneSix = some (false,order12) := by decide

theorem count_six (i : Bool) : (six i).length = 64 := by cases i <;> decide

set_option maxRecDepth 5000 in
set_option maxHeartbeats 900000 in
theorem filter_six (i : Bool) :
    (six i).filter (fun v => (reduce v).isSome) =
      if i then [] else [oneSix] := by cases i <;> decide

theorem clean_six (i : Bool) :
    clean (six i) = if i then [] else [some (false,order12)] := by
  have h : clean (six i) =
     ((six i).filter (fun v => (reduce v).isSome)).map reduce := by
    unfold clean keep
    rw [List.filter_map]
    rfl
  rw [h,filter_six]
  cases i <;> simp [sign_six]

theorem expand_six {R : Type*} [Ring R] (e : ℕ → R) (h : Law e) (i : Bool) :
    expand e (sixA i) * expand e sixB * expand e sixC * expand e sixD *
        expand e sixE * expand e (sixF i) = if i then 0 else top e := by
  simp only [← expand_times]
  change expand e (six i) = _
  rw [evaluate e h,clean_six]
  cases i <;> simp [top,order12,printed,result,word,mul_assoc]

end AbelSurface
