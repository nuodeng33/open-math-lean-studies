import Mathlib.Data.List.Defs

namespace KSElliptic.Tetrahedron

def columns : List (List Int) :=
  [[1,0,0],[0,1,0],[0,0,1],[1,-1,0],[1,0,-1],[0,1,-1]]

def pairs : Nat → List Nat
  | 0 => [0,1]
  | 1 => [0,2]
  | 2 => [0,3]
  | 3 => [1,2]
  | 4 => [1,3]
  | _ => [2,3]

def determinant : List (List Int) → Int
  | [[a,b,c],[d,e,f],[g,h,i]] => a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)
  | _ => 0

def sign : List Nat → Int
  | [] => 1
  | x::xs => (if (xs.filter (· < x)).length % 2 = 1 then -1 else 1) * sign xs

def coefficient (σ : List Nat) : Int :=
  let T := σ.map pairs
  let minor (i : Nat) :=
    determinant (((T.zip columns).filter (fun a => i ∈ a.1)).map Prod.snd)
  sign σ * sign T.flatten * minor 0 * minor 1 * minor 2 * minor 3

def total : Int :=
  (([0,1,2,3,4,5] : List Nat).permutations'.map coefficient).foldl (· + ·) 0

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2400000 in
theorem volume : total = -360 := by decide +kernel

theorem transferred : -(2^6 : Int) * total = 23040 := by
  rw [volume]
  decide +kernel

end KSElliptic.Tetrahedron