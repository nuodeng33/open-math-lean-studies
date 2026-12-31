import Mathlib.Data.List.Basic
import Mathlib.Data.Int.Basic

namespace PFGram

/-- Rows are twice the ordinary E8 root coordinates. -/
def roots : List (List ℤ) :=
  [[2,-2,0,0,0,0,0,0],[0,2,-2,0,0,0,0,0],
   [0,0,0,2,-2,0,0,0],[0,0,0,0,2,-2,0,0],
   [0,0,0,0,0,0,2,-2],[1,1,1,-1,-1,-1,-1,1],
   [0,0,0,0,0,0,2,2],[1,1,1,1,1,1,-1,-1]]

def dot4 (a b : List ℤ) : ℤ := -((List.zipWith (· * ·) a b).sum)

def member (a : List ℤ) : Bool :=
  a.length==8 && a.sum%4==0 && ((a.all (fun x => x%2==0)) || (a.all (fun x => x%2==1)))

theorem integral : roots.all member = true := by decide +kernel

theorem pairs : roots.map (fun a => roots.map (fun b => dot4 a b)) =
     [[-8,4,0,0,0,0,0,0],[4,-8,0,0,0,0,0,0],
      [0,0,-8,4,0,0,0,0],[0,0,4,-8,0,0,0,0],
      [0,0,0,0,-8,4,0,0],[0,0,0,0,4,-8,0,0],
      [0,0,0,0,0,0,-8,4],[0,0,0,0,0,0,4,-8]] := by decide +kernel

theorem dimensions :
    1*3*5*7*9*11*13*15*17*19*21=13749310575 ∧
    21*13749310575=288735522075 ∧ 21*6+1=127 := by decide +kernel

end PFGram
