import KSFullInf

namespace KSFull
open NineTable
def chiS : Signed :=
  ![(29, -1), (28, 1), (31, 1), (30, -1), (25, 1), (24, -1), (27, -1), (26, 1), (21, -1), (20, 1), (23, 1), (22, -1), (17, 1), (16, -1), (19, -1), (18, 1), (13, 1), (12, -1), (15, -1), (14, 1), (9, -1), (8, 1), (11, 1), (10, -1), (5, 1), (4, -1), (7, -1), (6, 1), (1, -1), (0, 1), (3, 1), (2, -1)]

/-- Signed matrices are given by columns, as in NineSpin. -/
def mat (g : Signed) (x y : C) : ℤ :=
   if x = (g y).1 then (g y).2 else 0

def quick (h : I → ℤ) (a b : C) : ℤ :=
  ((List.finRange 4).map fun i =>
    ((List.finRange 4).map fun j =>
        h (i,j) * crossForm (i,j) (letter a) (letter b)).sum).sum

theorem quickLift (h : I → ℤ) : lift2 (qform h) = quick h := by
  funext a b
  simp only [lift2,qform,Fintype.sum_prod_type,quick,
    ← List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange]

def selfFast (i : Fin 6) (a b : X) : ℤ :=
  ((List.finRange 4).map fun j => two i (a j) (b j)).sum

def first6 (i : Fin 6) (x y : C) : ℤ :=
  selfFast i (letter x).1 (letter y).1 + changeY i * selfFast i (letter x).2 (letter y).2

theorem fast6 (i : Fin 6) : lift2 (diagForm i) = first6 i := by
  funext a b
  simp only [lift2,diagForm,first6,self,selfFast,
    ← List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange]

def fast : V → Pairing C :=
 ![first6 1,first6 2,first6 3,
    first6 4,first6 5,quick h0, quick h1, quick h2]

theorem fastEq (i : V) : leg i = fast i := by
  fin_cases i
  · exact fast6 1
  · exact fast6 2
  · exact fast6 3
  · exact fast6 4
  · exact fast6 5
  · exact quickLift _
  · exact quickLift _
  · exact quickLift _

set_option maxRecDepth 4200
set_option maxHeartbeats 13000000


def full (p q : Pairing C) : Bool :=
   (List.finRange 32).all fun x => (List.finRange 32).all fun y => decide (p x y = q x y)

theorem fullEq {p q : Pairing C} (h : full p q = true) (x y : C) : p x y = q x y :=
  of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h x (List.mem_finRange _)) y
    (List.mem_finRange _))

theorem headMat : ∀ x y, head x y = mat complexUnit x y :=
   by
     rw [head, fast6]
     exact fullEq (by decide +kernel)

theorem actTranspose : ∀ i x y, mat (act i) x y = mat (gamma i) y x := by
   intro i
   apply fullEq (q := fun x y => mat (gamma i) y x)
   fin_cases i <;> decide +kernel

theorem sepTranspose : ∀ x y, mat sep x y = mat halfTest y x :=
  fullEq (q := fun x y => mat halfTest y x) (by decide +kernel)

end KSFull
