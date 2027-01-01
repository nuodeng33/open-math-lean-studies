import ObSquare

namespace FullRows
open Finset
variable {a : ℕ} (P : Tab a)

def mask (z : Word a) : Slots a → ℤ
  | none => 0
  | some (.inl i) => z.2.1 i + front P z.1 i
  | some (.inr i) => back P z.2.1 i + z.2.2 + step z.1 i

def size (z : Word a) : ℤ := (∑ i, z.1 i) + (∑ i, z.2.1 i) + z.2.2
def price (z : Word a) : ℤ := (∑ i, |z.1 i|) + (∑ i, |z.2.1 i|) + |z.2.2|
def scores (z : Word a) (i : Slots a) : ℤ := size z - 2 * mask P z i
def column (a : ℕ) (h c : ℤ) (j : Dim a) := h^j.val * c
def solution (h c : ℤ) : Word a :=
  (column a h c, fun i => -front P (column a h c) i, h*mass (column a h c))
def rate (a : ℕ) (h : ℤ) := 1+4*h*mass (column a h 1)

theorem c_next (h c : ℤ) (j : Fin a) :
    column a h c j.succ = h * column a h c j.castSucc := by
  simp [column,pow_succ',mul_assoc]

theorem c_total (h c : ℤ) :
    ∑ i, column a h c i = c + h * mass (column a h c) := by
  rw [Fin.sum_univ_succ]
  simp only [c_next,mass,mul_sum]
  congr 1
  simp [column]

variable {h : ℤ} (hp : Square P h)
include hp

theorem exact_mask (c : ℤ) (t : Slots a) : mask P (solution P h c) t = 0 := by
  rcases t with _|i|i
  · rfl
  · simp [mask,solution]
  · simp only [mask,solution,combined P hp]
    induction i using Fin.cases with
    | zero => simp [step]
    | succ i => simp [step,c_next]

theorem size_exact (c : ℤ) : size (solution P h c) = c := by
  simp only [size,solution,sum_neg_distrib,total_front P hp,c_total]
  ring

theorem kernel {z : Word a} (hz : ∀ t, mask P z t = 0) :
    z = solution P h (z.1 0) := by
  have e : z.2.1 = fun i => -front P z.1 i := by
    funext i
    exact eq_neg_of_add_eq_zero_left (hz (some (.inl i)))
  have u (i : Dim a) := hz (some (.inr i))
  simp only [mask,e,combined P hp,step] at u
  have f : z.2.2 = h * mass z.1 := by
    have d := u 0
    simp only [Fin.cases_zero,mul_zero,add_zero] at d
    omega
  have g : z.1 = column a h (z.1 0) := by
    funext j
    induction j using Fin.induction with
    | zero => simp [column]
    | succ j ih =>
      have d := u j.succ
      simp only [Fin.cases_succ] at d
      rw [c_next,← ih]
      omega
  refine Prod.ext g (Prod.ext ?_ ?_)
  · exact e.trans (congrArg (fun x => fun i => -front P x i) g)
  · exact f.trans (congrArg (fun x => h*mass x) g)

end FullRows
