import HyperTriad

/-! Exterior computation after the geometric input of three positive
    covectors, two fixed negative ones, and seventeen others. The latter
    seventeen need only be independent. No period or stability statement
    is asserted here. -/

namespace Triad.Frame

def volume (a b c : ℕ) : Form :=
  [(1,[a,b,c]),(-1,[a,c,b]),(-1,[b,a,c]),
   (1,[b,c,a]),(1,[c,a,b]),(-1,[c,b,a])]

def three (a b c : List ℕ) : Form :=
  (volume 0 1 2).map fun (v,w) =>
    (v, [a[w[0]!]!, b[w[1]!]!, c[w[2]!]!])

def positive : Form := [(-24,[0,1,2])]

def threeFold (a b c : List ℕ) : Form :=
  positive ++ (three a b c).map fun (v,w) => (4*v,w)

def start : Form := threeFold [3,4,5] [3,4,5] [3,4,5]

def group (i : ℕ) : Form := threeFold [i,3,4] [4,i+1,3] [3,4,i+2]

def step (u v : Form) : Form := (wedge u v).filter fun e => sign e.2 != 0

def paired : Form := wedge [(1,[3,20])] [(1,[4,21])]

def product : Form :=
  [start,group 5,group 8,group 11,group 14,group 17].foldl step paired

def body : Word :=
  [3,20,4,21,0,1,2,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19]

def top22 (w : Form) : ℤ :=
  w.foldl (fun total (v,r) =>
     if r.length = 22 ∧ r.all (· < 22) then total + v*sign r else total) 0

set_option maxHeartbeats 1600000

theorem oneWord : product = [(-24576,body)] := by decide +kernel
theorem orientation : sign body = -1 := by decide +kernel

theorem volume22 : top22 product = 24576 := by
  rw [oneWord]
  have hb : body.length = 22 ∧ body.all (· < 22) := by decide
  change (if body.length = 22 ∧ body.all (· < 22) then (0 : ℤ) + (-24576)*sign body else 0) = 24576
  rw [ite_eq_left hb, orientation]
  decide

theorem survives : top22 product ≠ 0 := by rw [volume22]; decide

end Triad.Frame