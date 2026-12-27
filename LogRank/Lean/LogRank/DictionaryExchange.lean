module

public import LogRank.LabelMoment

/-! For a new column, exchange all unused dictionary bits with a
separate array of independent bits. The exchange is a bijection
which fixes every answer in the earlier columns. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.FourTree

open Finset Grid Signal LogRank.Positive
variable {n t m q N k u : ℕ}

abbrev Book (n q : ℕ) := Leaf n → Fin q → Bool

def answer (a : Label n q) (d : Book n q) (y : Label n q) :=
  tree n (fun j => decide (a j = y j) || d j (y j))

def success (a : Rows t n q) (d : Dictionary t n q) (y : Label n q) : ℝ :=
  ∏ i, if answer (a i) (d i) y then (1:ℝ) else 0

def panel (a : Rows t n q) (d : Dictionary t n q) (c : Rows m n q) : ℝ :=
  ∏ i, success a d (c i)

theorem success_nn (a : Rows t n q) (d : Dictionary t n q) (y : Label n q) :
    0 ≤ success a d y :=
  prod_nonneg fun _ _ => by split <;> norm_num

theorem panel_nn (a : Rows t n q) (d : Dictionary t n q) (c : Rows m n q) :
    0 ≤ panel a d c :=
  prod_nonneg fun _ _ => success_nn _ _ _

def change (B : Finset (Leaf n)) (y : Label n q) (d : Dictionary t n q)
    (r : Refresh t n) : Dictionary t n q :=
  fun i j z => if j ∉ B ∧ z = y j then r i j else d i j z

def trade (B : Finset (Leaf n)) (y : Label n q) (p : Dictionary t n q × Refresh t n) :
    Dictionary t n q × Refresh t n :=
  (change B y p.1 p.2,fun i j => if j ∉ B then p.1 i j (y j) else p.2 i j)

theorem trade_twice (B : Finset (Leaf n)) (y : Label n q) :
    Function.Involutive (trade (t := t) B y) := by
  rintro ⟨d,r⟩
  apply Prod.ext
  · funext i j z
    by_cases h : j ∈ B
    · simp [trade,change,h]
    by_cases he : z = y j <;> simp [trade,change,h,he]
  funext i j
  by_cases h : j ∈ B <;> simp [trade,change,h]

theorem panel_change (a : Rows t n q) (d : Dictionary t n q) (c : Rows m n q)
    (y : Label n q) (r : Refresh t n) :
    panel a (change (spent a c y) y d r) c = panel a d c := by
  unfold panel success
  apply prod_congr rfl
  intro k _
  apply prod_congr rfl
  intro i _
  have he (j : Leaf n) : change (spent a c y) y d r i j (c k j) = d i j (c k j) :=
    ite_eq_right (fun h => h.1 (from_col a c y j k h.2))
  simp only [answer,he]
  rfl

def reply (a : Rows t n q) (d : Dictionary t n q) (c : Rows m n q)
    (y : Label n q) (i : Fin t) (j : Leaf n) (b : Bool) :=
  if j ∈ spent a c y then decide (a i j = y j) || d i j (y j) else b

theorem success_change (a : Rows t n q) (d : Dictionary t n q) (c : Rows m n q)
    (y : Label n q) (r : Refresh t n) :
    success a (change (spent a c y) y d r) y =
      ∏ i, accepts (reply a d c y i) (r i) := by
  apply prod_congr rfl
  intro i _
  have he (j : Leaf n) : (decide (a i j = y j) ||
      change (spent a c y) y d r i j (y j)) = reply a d c y i j (r i j) := by
    by_cases h : j ∈ spent a c y
    · unfold change reply
      rw [ite_eq_right (fun z => z.1 h),ite_eq_left h]
    have hu : a i j ≠ y j := fun he => h (from_row a c y j i he)
    unfold change reply
    rw [ite_eq_left ⟨h,rfl⟩,ite_eq_right h]
    simp [hu]
  simp only [accepts,answer,he]

end LogRank.FourTree
