import FirstPoleTiedCentralRead

/-! The sixth and seventh triangular corrections act on both affine coefficients before reduction. -/
namespace MultiplicationBudget.BReflection.Balanced.Compensated
noncomputable section
set_option maxRecDepth 96000
set_option maxHeartbeats 25000000

open Sparse

variable {K : Type} [CommRing K]

def addressI6 : List (IP × IP) :=
    [(rawPart 0 6,[(0,1)]),
     (I4,[(4722366482869645213697,2)]),
     (I6,[(0,-1)])]

theorem checkI6 : check addressI6=true := by decide +kernel

theorem changeI6 (R S : K) (w : Fin 11 → K) :
    read (vec R S w) I6=
      read (vec R S w) (rawPart 0 6)+2*w 0*S*read (vec R S w) I4 := by
  have u := check_sound (vec R S w) addressI6 checkI6
  simp only [addressI6,value,eval_unit,eval_second,eval_neg] at u
  linear_combination -u

def addressI7 : List (IP × IP) :=
    [(rawPart 0 7,[(0,1)]),
     (I6,[(1,2)]),
     (I5,[(0,2)]),
     (I4,[(4096,2),(4722366482869645213697,-3)]),
     (I7,[(0,-1)])]

theorem checkI7 : check addressI7=true := by decide +kernel

theorem changeI7 (R S : K) (w : Fin 11 → K) :
    read (vec R S w) I7=
      read (vec R S w) (rawPart 0 7)+2*w 0*read (vec R S w) I6+
      2*read (vec R S w) I5+(2*w 2-3*w 0*S)*read (vec R S w) I4 := by
  have u := check_sound (vec R S w) addressI7 checkI7
  simp only [addressI7,value,eval_unit,eval_dub,eval_twice,eval_adjust,eval_neg] at u
  linear_combination -u

def addressJ6 : List (IP × IP) :=
    [(rawPart 1 6,[(0,1)]),
     (J4,[(4722366482869645213697,2)]),
     (J6,[(0,-1)])]

theorem checkJ6 : check addressJ6=true := by decide +kernel

theorem changeJ6 (R S : K) (w : Fin 11 → K) :
    read (vec R S w) J6=
      read (vec R S w) (rawPart 1 6)+2*w 0*S*read (vec R S w) J4 := by
  have u := check_sound (vec R S w) addressJ6 checkJ6
  simp only [addressJ6,value,eval_unit,eval_second,eval_neg] at u
  linear_combination -u

def addressJ7 : List (IP × IP) :=
    [(rawPart 1 7,[(0,1)]),
     (J6,[(1,2)]),
     (J5,[(0,2)]),
     (J4,[(4096,2),(4722366482869645213697,-3)]),
     (J7,[(0,-1)])]

theorem checkJ7 : check addressJ7=true := by decide +kernel

theorem changeJ7 (R S : K) (w : Fin 11 → K) :
    read (vec R S w) J7=
      read (vec R S w) (rawPart 1 7)+2*w 0*read (vec R S w) J6+
      2*read (vec R S w) J5+(2*w 2-3*w 0*S)*read (vec R S w) J4 := by
  have u := check_sound (vec R S w) addressJ7 checkJ7
  simp only [addressJ7,value,eval_unit,eval_dub,eval_twice,eval_adjust,eval_neg] at u
  linear_combination -u

#print axioms checkI6
#print axioms changeI6
#print axioms checkI7
#print axioms changeI7
#print axioms checkJ6
#print axioms changeJ6
#print axioms checkJ7
#print axioms changeJ7
end
end MultiplicationBudget.BReflection.Balanced.Compensated
