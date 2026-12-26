module

public import TensorFrontiers.TR19.Clifford.Halve

/-! Sign rules for products of three and four different generators. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open StructureCompetition.BinaryMode Module
open scoped RealInnerProductSpace Classical

namespace TensorFrontiers.TR19.Clifford

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]


variable {A B X Y : Op E} {V : Submodule ℝ E}

theorem Anti.cc (h : Anti A X) (g : Anti B X) : Commute (A * B) X := by
  show A * B * X = X * (A * B)
  rw [mul_assoc,g,mul_neg,← mul_assoc,h,neg_mul,neg_neg,mul_assoc]

theorem Anti.ca (h : Anti A X) (g : Commute B X) : Anti (A * B) X := by
  rw [Anti,mul_assoc,g.eq,← mul_assoc,h,neg_mul,mul_assoc]

theorem comm_anti (h : Commute A X) (g : Anti B X) : Anti (A * B) X := by
  rw [Anti,mul_assoc,g,mul_neg,← mul_assoc,h.eq,mul_assoc]

theorem comm_comm (h : Commute A X) (g : Commute B X) : Commute (A * B) X := by
  show A * B * X = X * (A * B)
  rw [mul_assoc,g.eq,← mul_assoc,h.eq,mul_assoc]

theorem Anti.square (h : Anti A B) (ha : A * A = -1) (hb : B * B = -1) :
    A * B * (A * B) = -1 := by
  rw [← mul_assoc, mul_assoc A B A, h.symm, mul_neg, ← mul_assoc, ha,
    neg_one_mul,neg_neg,hb]

theorem comm_square (h : Commute A B) (ha : A * A = -1) (hb : B * B = -1) :
    A * B * (A * B) = 1 := by
  rw [← mul_assoc, mul_assoc A B A, h.symm.eq, ← mul_assoc, ha,
    neg_one_mul, neg_mul,hb,neg_neg]

variable {s : ℕ} (G : System s E)

def System.t (i j l : ℕ) : Op E := G.J i * G.J j * G.J l
def System.q (i j l m : ℕ) : Op E := (G.J i * G.J j) * (G.J l * G.J m)

theorem System.square_t {i j l : ℕ} (h : i < j ∧ j < l ∧ l < s) :
    G.t i j l * G.t i j l = 1 :=
  comm_square ((G.anti i l (by omega) (by omega) (by omega)).cc (G.anti j l (by omega) (by omega) (by omega)))
    ((G.anti i j (by omega) (by omega) (by omega)).square (G.negSq _ (by omega)) (G.negSq _ (by omega)))
    (G.negSq l (by omega))

theorem System.square_q {i j l m : ℕ} (h : i < j ∧ j < l ∧ l < m ∧ m < s) :
    G.q i j l m * G.q i j l m = 1 :=
  comm_square (comm_comm ((G.anti i l (by omega) (by omega) (by omega)).cc (G.anti j l (by omega) (by omega) (by omega))).symm
    ((G.anti i m (by omega) (by omega) (by omega)).cc (G.anti j m (by omega) (by omega) (by omega))).symm).symm
    ((G.anti i j (by omega) (by omega) (by omega)).square (G.negSq _ (by omega)) (G.negSq _ (by omega)))
    ((G.anti l m (by omega) (by omega) (by omega)).square (G.negSq _ (by omega)) (G.negSq _ (by omega)))

theorem System.q_out {i j l m a : ℕ} (h : i < j ∧ j < l ∧ l < m ∧ m < a ∧ a < s) :
    Commute (G.q i j l m) (G.J a) :=
  comm_comm
    ((G.anti i a (by omega) (by omega) (by omega)).cc
      (G.anti j a (by omega) (by omega) (by omega)))
    ((G.anti l a (by omega) (by omega) (by omega)).cc
      (G.anti m a (by omega) (by omega) (by omega)))

theorem System.q_flip {i j l m : ℕ} (h : i < j ∧ j < l ∧ l < m ∧ m < s) :
    Anti (G.q i j l m) (G.J m) :=
  comm_anti
    ((G.anti i m (by omega) (by omega) (by omega)).cc
      (G.anti j m (by omega) (by omega) (by omega)))
    ((G.anti l m (by omega) (by omega) (by omega)).ca (Commute.refl _))

theorem Invariant.q {G : System s E} (hv : Invariant G V) {i j l m : ℕ}
    (h : i < j ∧ j < l ∧ l < m ∧ m < s) : Stable V (G.q i j l m) :=
  ((hv i (by omega)).mul (hv j (by omega))).mul ((hv l (by omega)).mul (hv m (by omega)))

/-- True is the anticommuting sign. -/
def Swap (A X : Op E) (b : Bool) : Prop := if b then Anti A X else Commute A X

theorem Swap.mul {b c : Bool} (ha : Swap A X b) (hb : Swap B X c) :
    Swap (A * B) X (b ^^ c) := by
  cases b <;> cases c
  · exact comm_comm ha hb
  · exact comm_anti ha hb
  · exact Anti.ca ha hb
  · exact Anti.cc ha hb

theorem Swap.rev {b : Bool} (ha : Swap A X b) : Swap X A b := by
  cases b
  · exact Commute.symm ha
  · exact Anti.symm ha

def parity (i j l m a : ℕ) :=
  ((i != a) ^^ (j != a)) ^^ ((l != a) ^^ (m != a))

theorem System.swap {i a : ℕ} (hi : i < s) (ha : a < s) :
    Swap (G.J i) (G.J a) (i != a) := by
  by_cases h : i = a
  · subst i; simp [Swap]
  simpa [Swap,h] using G.anti i a hi ha h

theorem System.swap_q {i j l m a : ℕ} (h : i < j ∧ j < l ∧ l < m ∧ m < s)
    (ha : a < s) : Swap (G.q i j l m) (G.J a) (parity i j l m a) :=
  ((G.swap (i := i) (by omega) ha).mul (G.swap (i := j) (by omega) ha)).mul
    ((G.swap (i := l) (by omega) ha).mul (G.swap (i := m) (by omega) ha))

theorem System.quartics {i j l m a b c d : ℕ}
    (h : i < j ∧ j < l ∧ l < m ∧ m < s) (g : a < b ∧ b < c ∧ c < d ∧ d < s)
    (e : ((parity i j l m a ^^ parity i j l m b) ^^
      (parity i j l m c ^^ parity i j l m d)) = false) :
    Commute (G.q i j l m) (G.q a b c d) := by
  have hq := (((G.swap_q (a := a) h (by omega)).rev.mul
    (G.swap_q (a := b) h (by omega)).rev).mul
    ((G.swap_q (a := c) h (by omega)).rev.mul
    (G.swap_q (a := d) h (by omega)).rev)).rev
  rw [e] at hq
  exact hq

end TensorFrontiers.TR19.Clifford
