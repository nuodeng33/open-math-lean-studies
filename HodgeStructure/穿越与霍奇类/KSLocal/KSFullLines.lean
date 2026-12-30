import Mathlib.Algebra.Group.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Basic

/-!
All line identities in the two support diagrams hold over any
additive abelian group. In particular no division by two has been
performed on torsion coordinates.
-/
namespace KSLocal

variable {T : Type*} [AddCommGroup T]

structure Chart (T : Type*) where
  x : T
  w : T
  a : T
  b : T

namespace Chart
variable (v : Chart T)

def y := v.x - v.a - v.b
def z := v.w - v.a + v.b
def c := v.x + v.w - v.a
def d := v.x - v.w - v.b

def h : Fin 4 → T := ![v.w + v.b, v.a - v.w, v.x - v.b, v.x - v.a]

theorem h₁ (e : v.h 0 = 0) :
    v.w = -v.b ∧ v.y = v.c ∧ v.d = v.x ∧ v.z = -v.a := by
  change v.w + v.b = 0 at e
  have w := eq_neg_of_add_eq_zero_left e
  exact ⟨w,by rw [y,c,w]; abel,by rw [d,w]; abel,by rw [z,w]; abel⟩

theorem h₂ (e : v.h 1 = 0) :
    v.a = v.w ∧ v.y = v.d ∧ v.c = v.x ∧ v.z = v.b := by
  change v.a - v.w = 0 at e
  have a := sub_eq_zero.mp e
  exact ⟨a,by rw [y,d,a],by rw [c,a]; abel,by rw [z,a]; abel⟩

theorem h₃ (e : v.h 2 = 0) :
    v.x = v.b ∧ v.z = v.c ∧ v.d = -v.w ∧ v.y = -v.a := by
  change v.x - v.b = 0 at e
  have x := sub_eq_zero.mp e
  exact ⟨x,by rw [z,c,x]; abel,by rw [d,x]; abel,by rw [y,x]; abel⟩

theorem h₄ (e : v.h 3 = 0) :
    v.x = v.a ∧ v.z = -v.d ∧ v.c = v.w ∧ v.y = -v.b := by
  change v.x - v.a = 0 at e
  have x := sub_eq_zero.mp e
  exact ⟨x,by rw [z,d,x]; abel,by rw [c,x]; abel,by rw [y,x]; abel⟩

def alternate : Chart T := ⟨v.c,v.d,v.y,v.z⟩

def invert (q : Chart T) : Chart T :=
  ⟨q.x+q.w-q.a, q.x-q.w-q.b, q.x-q.a-q.b, q.w-q.a+q.b⟩

theorem changeBack : invert v.alternate = v := by
  cases v
  unfold invert alternate
  simp only [y,z,c,d]
  congr 1 <;> abel

theorem changeOver : (invert v).alternate = v := by
  cases v
  unfold invert alternate
  simp only [y,z,c,d]
  congr 1 <;> abel

def change : Chart T ≃ Chart T :=
  ⟨alternate,invert,changeBack,changeOver⟩

def crossing : Fin 6 → Fin 4 × Fin 4 :=
  ![(0,1),(0,2),(3,1),(3,2),(0,3),(1,2)]

def pairs (s t : T) : Fin 6 → Chart T :=
  ![⟨s,t,t,-t⟩,⟨s,-s,t,s⟩,⟨s,s,s,t⟩,⟨s,t,s,s⟩,⟨s,t,s,-t⟩,⟨s,t,t,s⟩]

def secondTable (s t : T) : Fin 6 → Chart T :=
  ![⟨s,s,s,-t⟩,⟨-t,s,-t,-t⟩,⟨s,-t,-t,t⟩,⟨t,-t,-s,t⟩,⟨t,s,t,-s⟩,⟨s,-t,-t,s⟩]

def other : Fin 6 → T := ![v.w,v.a,v.b,v.w,v.w,v.w]

def meets (i : Fin 6) : Prop := v.h (crossing i).1 = 0 ∧ v.h (crossing i).2 = 0

theorem parameterizes (i : Fin 6) (s t : T) : (pairs s t i).meets i := by
  fin_cases i <;> simp [meets,crossing,pairs,h]

theorem bothTables (i : Fin 6) (s t : T) :
    (pairs s t i).alternate = secondTable s t i := by
  fin_cases i <;> simp [pairs,secondTable,alternate,c,d,y,z,Chart.mk.injEq] <;> abel

theorem identifies (i : Fin 6) (e : v.meets i) :
    pairs v.x (v.other i) i = v := by
  cases v with
  | mk x w a b =>
    fin_cases i <;>
      simp [meets,crossing,h,pairs,other,Chart.mk.injEq,sub_eq_zero,add_eq_zero_iff_eq_neg] at e ⊢ <;>
      grind

theorem coordinates (i : Fin 6) (e : v.meets i) :
    v.alternate = secondTable v.x (v.other i) i := by
  rw [←bothTables,v.identifies i e]

end Chart
end KSLocal
