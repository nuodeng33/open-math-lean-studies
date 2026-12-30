import KSFullLines
import Mathlib.Data.Matrix.Basic

namespace KSLocal
open Finset

variable {I K : Type*} [Fintype I] [DecidableEq I] [Ring K]

abbrev PairBox (I K : Type*) := Matrix I I K
abbrev FourBox (I K : Type*) := I → I → I → I → K

/-- In order (x,w,a,b), keep x and a. In order (c,d,y,z),
this is the map out of the fourth support. -/
def cup₁ (F : PairBox I K) : FourBox I K :=
  fun i j k l => F i k * (1 : PairBox I K) j l

def cup₄ (F : PairBox I K) : FourBox I K :=
  fun i j k l => (1 : PairBox I K) i k * F j l

def cap₂ (M : FourBox I K) : PairBox I K :=
  Matrix.of fun i l => ∑ j, M i j j l

def cap₃ (M : FourBox I K) : PairBox I K :=
  Matrix.of fun j k => ∑ i, M i j k i

def last (F : PairBox I K) := ∑ i, F i i

theorem mixed (F : PairBox I K) :
    cap₂ (cup₁ F) = F ∧ cap₂ (cup₄ F) = F ∧
    cap₃ (cup₁ F) = F ∧ cap₃ (cup₄ F) = F := by
  refine ⟨?_,?_,?_,?_⟩ <;> ext i j <;>
    simp [cap₂,cap₃,cup₁,cup₄,Matrix.one_apply,mul_ite,ite_mul]

omit [Fintype I] in
theorem initial (r : K) :
    cup₁ (r • (1:PairBox I K)) = cup₄ (r • (1:PairBox I K)) := by
  funext i j k l
  simp [cup₁,cup₄,Matrix.one_apply,ite_mul,mul_ite]

omit [DecidableEq I] in
theorem finalPair (P : FourBox I K) : last (cap₂ P) = last (cap₃ P) :=
  Finset.sum_comm

omit [DecidableEq I] in
theorem cap₂_sub (P Q : FourBox I K) :
    cap₂ (P-Q) = cap₂ P - cap₂ Q := by
  ext i j
  simp [cap₂,sum_sub_distrib]

omit [DecidableEq I] in
theorem cap₃_sub (P Q : FourBox I K) :
    cap₃ (P-Q) = cap₃ P - cap₃ Q := by
  ext i j
  simp [cap₃,sum_sub_distrib]

omit [DecidableEq I] in
theorem cap₂_add (P Q : FourBox I K) :
    cap₂ (P+Q) = cap₂ P + cap₂ Q := by
  ext i j
  simp [cap₂,sum_add_distrib]

omit [DecidableEq I] in
theorem cap₃_add (P Q : FourBox I K) :
    cap₃ (P+Q) = cap₃ P + cap₃ Q := by
  ext i j
  simp [cap₃,sum_add_distrib]

omit [Fintype I] in
theorem cup₁_neg (F : PairBox I K) : cup₁ (-F) = -cup₁ F := by
  funext i j k l
  simp [cup₁]

omit [Fintype I] in
theorem cup₄_neg (F : PairBox I K) : cup₄ (-F) = -cup₄ F := by
  funext i j k l
  simp [cup₄]

omit [DecidableEq I] in
theorem last_sub (P Q : PairBox I K) :
    last (P-Q) = last P - last Q := by
  simp [last,sum_sub_distrib]

end KSLocal
