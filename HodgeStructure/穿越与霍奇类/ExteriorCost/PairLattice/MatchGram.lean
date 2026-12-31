import MatchIntegral

namespace PairLattice

abbrev Root := ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ
abbrev Plane := ℤ × ℤ
abbrev Side := Plane × Root
abbrev K3 := Plane × Side × Side

/-- Negative E8. The eighth vertex meets the third. -/
def eEight (x y : Root) : ℤ :=
  let (a,b,c,d,e,f,g,h) := x
  let (j,k,l,m,n,p,q,r) := y
  (-2)*(a*j+b*k+c*l+d*m+e*n+f*p+g*q+h*r) +
    (a*k+b*l+c*m+d*n+e*p+f*q+c*r) +
    (b*j+c*k+d*l+e*m+f*n+g*p+h*l)

def plane (x y : Plane) : ℤ := x.1*y.2 + x.2*y.1
def side (x y : Side) : ℤ := plane x.1 y.1 + eEight x.2 y.2
def gram (x y : K3) : ℤ := plane x.1 y.1 + side x.2.1 y.2.1 + side x.2.2 y.2.2
def polar (d : ℤ) (x : K3) : ℤ := x.1.2+d*x.1.1

def root : ℕ → Side
  | 0 => ((1,-1),0)
  | 1 => (0,1,0,0,0,0,0,0,0)
  | 2 => (0,0,0,1,0,0,0,0,0)
  | 3 => (0,0,0,0,0,1,0,0,0)
  | _ => (0,0,0,0,0,0,0,1,0)

def symp : ℕ → Bool → Side
  | 0,false => ((1,0),0)
  | 0,true  => ((0,1),0)
  | 1,false => (0,1,0,0,0,0,0,0,0)
  | 1,true  => (0,0,1,0,0,0,0,0,0)
  | 2,false => (0,1,0,1,0,0,0,0,0)
  | 2,true  => (0,0,0,0,0,0,0,0,1)
  | 3,false => (0,0,0,0,1,0,0,0,1)
  | 3,true  => (0,0,0,0,0,1,0,0,0)
  | _,false => (0,0,0,0,1,0,1,0,1)
  | _,true  => (0,0,0,0,0,0,0,1,0)

def embed (v : ℕ → Side) (i : Fin 10) : K3 :=
  if i.val < 5 then (0,v i.val,0) else (0,0,v (i.val-5))

def other (i : Fin 10) (t : Bool) := embed (fun n => symp n t) i

theorem zero_polar (v : ℕ → Side) (i : Fin 10) (d : ℤ) : polar d (embed v i) = 0 := by
  unfold embed
  split <;> simp [polar]

set_option maxHeartbeats 4000000
set_option maxRecDepth 50000

def standard (d : ℤ) : Marked (polar d) gram where
  f := ((0,1),0,0)
  unit := by simp [polar]
  odd := embed root
  odd_kill i := zero_polar _ i _
  diag := by decide +kernel
  orth := by decide +kernel
  even := other
  even_kill i t := by rw [other,zero_polar]; rfl
  paired := by decide +kernel
  away := by decide +kernel

end PairLattice
