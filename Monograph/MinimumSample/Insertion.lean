module

public import MinimumSample.Weight

@[expose] public section
namespace MultiplicationBudget.MinimumSample
open FrequencyPacking DiscreteFourier Finset MeasureTheory
noncomputable section

open scoped BigOperators
variable {A : Type} [Fintype A] {x : A → ℕ} {w : ℕ → ℝ} {k n : ℕ} {t : ℝ}
variable {B : Type} [Fintype B] {y : B → ℤ} {a : ℤ}


def cast (x : A → ℕ) (i : A) : ℤ := x i

def doneAt (x : A → ℕ) (y : B → ℤ) (a : ℤ) (k : Fin (n+1))
    (p : Fin (n+1) → A) (b : B) :=
  (∀ j, x (p k) ≤ x (p j)) ∧ samples (cast x) (n+1) p + y b = a

open Classical in
def score (x : A → ℕ) (y : B → ℤ) (a : ℤ) (k : Fin (n+1))
    (p : Fin (n+1) → A) (b : B) :=
  if doneAt x y a k p b then (1:ℝ) else 0

omit [Fintype A] [Fintype B] in
lemma covered (x : A → ℕ) (y : B → ℤ) (a : ℤ) (p : Fin (n+1) → A) (b : B) :
    (if samples (cast x) (n+1) p + y b = a then (1:ℝ) else 0) ≤
      ∑ k, score x y a k p b := by
  have pos (i : Fin (n+1)) (_ : i ∈ univ) : 0 ≤ score x y a i p b :=
    by unfold score;split <;>norm_num
  split
  next successful =>
    obtain ⟨i,eq⟩ := witnessed x p
    have valid : doneAt x y a i p b :=
      ⟨(below x p _).mp eq.ge,successful⟩
    exact le_trans (by rw [score,ite_eq_left valid]) (single_le_sum pos (mem_univ i))
  exact sum_nonneg pos

def insert (k : Fin (n+1)) (p : Fin n → A) (i : A) :=
  (Fin.insertNthEquiv (fun _ => A) k) (i,p)

omit [Fintype A] [Fintype B] in
lemma required [NeZero n] {k : Fin (n+1)} {p : Fin n → A} {i : A} {b : B}
    (hit : doneAt x y a k (insert k p i) b) :
    x i ≤ least x p ∧ (x i:ℤ)+(samples (cast x) n p + y b) = a := by
  obtain ⟨low,eq⟩ := hit
  simp only [insert,Fin.insertNthEquiv_apply,Fin.insertNth_apply_same] at low
  refine ⟨(below x p _).mpr (fun j => ?_),?_⟩
  · simpa only [Fin.insertNth_apply_succAbove] using low (k.succAbove j)
  rw [samples,Fin.sum_univ_succAbove _ k] at eq
  simp only [insert,Fin.insertNthEquiv_apply,Fin.insertNth_apply_same,
    Fin.insertNth_apply_succAbove,add_assoc] at eq
  exact eq

end
end MultiplicationBudget.MinimumSample
