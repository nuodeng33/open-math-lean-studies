import Mathlib.Data.Int.Basic

/-! Finite arithmetic of a connected trace on 22 slots.
    Signed columns encode the four by four matrices of two-forms.
    The proof of the Chern character expansion is separate. -/

namespace HyperCycle

abbrev Mat := List (ℤ × ℕ)

def eye : Mat := [(1,0),(1,1),(1,2),(1,3)]

def neg (z : Mat) : Mat := z.map fun (s,i) => (-s,i)

def compose (a b : Mat) : Mat :=
  b.map fun (s,i) =>
    let (v,j) := a[i]!
    (s*v,j)

def t : Mat := [(-1,1),(1,0),(-1,3),(1,2)]
def r : Mat := [(-1,2),(1,3),(1,0),(-1,1)]
def s : Mat := [(-1,3),(-1,2),(1,1),(1,0)]
def d : Mat := [(-1,1),(1,0),(1,3),(-1,2)]
def e : Mat := [(-1,2),(-1,3),(1,0),(1,1)]
def f : Mat := [(-1,3),(1,2),(-1,1),(1,0)]

def mul (ms : List Mat) : Mat := ms.foldl compose eye
def tr (a : Mat) : ℤ :=
  a.zipIdx.foldl (fun q ((v,j),i) => if i = j then q+v else q) 0

def exchange (xs ys : List Mat) : Bool :=
  xs.all fun a => ys.all fun b =>
     decide (compose a b = compose b a)

def anti (a b c : Mat) : Bool :=
  [(a,b),(b,c),(c,a)].all fun (u,v) => decide (compose u v = neg (compose v u))

theorem positive : mul [t,r,s] = eye ∧ anti t r s = true := by decide +kernel
theorem negative : mul [d,e,f] = neg eye ∧ anti d e f = true := by decide +kernel
theorem commute : exchange [t,r,s] [d,e,f] = true := by decide +kernel
theorem finalAxis : mul (List.replicate 16 f) = eye := by decide +kernel

def word : List Mat := [t,r,s,d,e,f] ++ List.replicate 16 f

theorem wordTrace : tr (mul word) = -4 := by decide +kernel

/-- All directed neighbors and their weights. Labels are zero-based. -/
def adj (i : ℕ) : List (ℕ × ℤ) :=
  [(if i = 21 then (0,2) else (i+1,1)),
   (if i = 0 then (21,-2) else (i-1,-1))]

/-- Remaining steps prior to closing at vertex 0. -/
def paths : ℕ → ℕ → List ℕ → List ℤ
  | 0,i,_ => (adj i).filterMap (fun (j,w) => if j = 0 then some w else none)
  | n+1,i,used =>
    (adj i).flatMap fun (j,w) =>
      if j ∈ used then []
      else (paths n j (j :: used)).map (w * ·)

theorem bothDirections : paths 21 0 [0] = [2,2] := by decide +kernel

/-- Shift a minus label to the front across the remaining plus labels. -/
def shuffle : ℕ → ℕ → ℤ
  | 0,_ => 1
  | _+1,0 => 1
  | i+1,j+1 => shuffle i (j+1) + (-1)^(i+1)*shuffle (i+1) j
termination_by i j => i+j

def shPos : ℤ := (-1)^3 * shuffle 2 3
def shNeg : ℤ := shuffle 3 2

theorem shuffles : shPos = -2 ∧ shNeg = 2 := by decide +kernel

def raw : ℤ := tr (mul word) * 6 *
    (shPos * 6 + shNeg * (2*(1-1-1)))

theorem traceValue : raw = 384 := by
  unfold raw
  rw [wordTrace, shuffles.1, shuffles.2]
  decide

def doubled : ℤ := -raw * (paths 21 0 [0]).sum

theorem coefficient : doubled = 2 * (-768) := by
  unfold doubled
  rw [traceValue,bothDirections]
  decide

theorem survives : doubled ≠ 0 := by rw [coefficient]; decide

end HyperCycle