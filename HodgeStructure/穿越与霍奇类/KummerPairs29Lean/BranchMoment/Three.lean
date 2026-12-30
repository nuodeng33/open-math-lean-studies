namespace BranchMoment

def points (p h : Nat) : Nat :=
  2 + ((List.range p).map (fun x =>
    ((List.range p).filter (fun y =>
      (y*y)%p == ((x+2)*(x*x*x + h + 3*(p-x)))%p)).length)).sum

def checkOne (r : Int) (p h : Nat) (a : Int) : Bool :=
  (r*(r+1))%p != 0 && ((r+1)*h-2*(r-1))%p == 0 &&
  (h*h)%p != 4%p && p+1 == (points p h : Int)+a && a%p != 0

def diffSquare (p : Nat) (a : Int) (q : Nat) (b : Int) : Bool :=
  let w := (4*p-a*a)*(4*q-b*b)
  0 < w && (List.range (w.toNat+1)).all (fun x => ((x*x : Nat) : Int) != w)

def casesThree : List (Int × Nat × Nat × Int × Nat × Nat × Int) :=
  [(3, 5, 1, 3, 7, 1,-1), (-3, 5, 4,-3, 7, 4, 2),
   (9, 7, 3, 2,11, 6,-3), (27, 5, 4,-3,11, 5, 3), (-27, 5, 1, 3, 7, 0,-4)]

def checkedThree (s : Int × Nat × Nat × Int × Nat × Nat × Int) : Bool :=
  let (r,p,h,a,q,k,b) := s
  checkOne r p h a && checkOne r q k b && diffSquare p a q b

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 5000 in
theorem low_checked : casesThree.all checkedThree = true := by
  decide +kernel

theorem low_cases (r : Int) (hr : r=3 ∨ r= -3 ∨ r=9 ∨ r=27 ∨ r= -27) :
    ∃ p h a q k b, checkedThree (r,p,h,a,q,k,b) = true := by
  have sub : ∃ p h a q k b, (r,p,h,a,q,k,b) ∈ casesThree := by
    rcases hr with h|h|h|h|h <;> subst r
    · exact ⟨5,1,3,7,1,-1,by decide⟩
    · exact ⟨5,4,-3,7,4,2,by decide⟩
    · exact ⟨7,3,2,11,6,-3,by decide⟩
    · exact ⟨5,4,-3,11,5,3,by decide⟩
    · exact ⟨5,1,3,7,0,-4,by decide⟩
  obtain ⟨p,h,a,q,k,b,w⟩ := sub
  exact ⟨p,h,a,q,k,b,List.all_eq_true.mp low_checked _ w⟩

theorem j_conversion {R : Type} [Lean.Grind.CommRing R] (r h : R)
    (w : (r+1)*h = 2*(r-1)) :
    6912*(2*h+5)^3*r =
      27*(r+1)*(9*r+1)^3*((2-h)^3*(2+h)) := by
  grind

end BranchMoment
