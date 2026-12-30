import KSFinalSfIndependent

namespace KSFinal
noncomputable section
namespace Surface
open CellCost Dyadic.Fermat Dyadic.Fermat.Letter

variable {a : ℕ}

variable {S : Word} {n : ℕ}

def mapSignal (a : ℕ) : Word →+ Value a where
  toFun := signal a
  map_zero' := signal_zero a
  map_add' := signal_add a

def payoff (t : Value a) : Word →+ ℤ where
  toFun S := score t (signal a S)
  map_zero' := by rw [signal_zero,score_zero]
  map_add' S T := by rw [signal_add,score_add]

theorem payoff_eq (t : Value a) (S : Word) : payoff t S=score t (signal a S) := rfl

theorem Build.nsmul (h : Build a S n) (m : ℕ) : Build a (m • S) (m*n) := by
  induction m with
  | zero => rw [zero_smul,zero_mul];exact .nil
  | succ m ih => rw [succ_nsmul,Nat.succ_mul];exact .add ih h

theorem Build.batch {ι : Type} [Fintype ι] {W : ι → Word} {P : ι→ℕ}
    (h : ∀ i, Build a (W i) (P i)) : Build a (∑ i, W i) (∑ i, P i) := by
  classical
  have he : ∀ s : Finset ι, Build a (∑ i∈s,W i) (∑ i∈s,P i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty];exact .nil
    | @insert i t hi ih => simp only [Finset.sum_insert hi];exact .add (h i) ih
  exact he Finset.univ

theorem Build.batch_one {N : ℕ} {W : Fin N → Word}
    (h : ∀ i, Build a (W i) 1) : Build a (∑ i, W i) N := by
  simpa using Build.batch h

theorem Build.repeat_one {N : ℕ} {W : Fin N → Word}
    (h : ∀ i, Build a (W i) 1) (n : Fin N→ℕ) :
    Build a (∑ i, n i • W i) (∑ i, n i) := by
  simpa only [mul_one] using Build.batch (fun i => (h i).nsmul (n i))

end Surface
end
end KSFinal
