import CaRead

namespace CanonicalRows

variable {ι V A K : Type} [DecidableEq ι] [Ring A] [Field K] [Algebra K A]

theorem slots_units (s : Finset ι) (n : ℕ) (h : s.card = n) :
    slots s (List.replicate n (1 : ι → A)) = n.factorial • (1 : A) := by
  induction n generalizing s with
  | zero => simp [slots]
  | succ n ih =>
    rw [List.replicate_succ,slots_cons]
    have e : ∀ i ∈ s, (1 : ι → A) i * slots (s.erase i) (List.replicate n (1 : ι → A)) =
        n.factorial • (1 : A) := by
      intro i hi
      rw [ih _ (by rw [Finset.card_erase_of_mem hi,h];omega)]
      exact one_mul _
    rw [Finset.sum_congr rfl e, Finset.sum_const,h,← mul_smul,Nat.factorial_succ]

theorem slots_tail (s : Finset ι) (α : List (ι → A)) (n : ℕ)
    (h : s.card = α.length + n) :
    slots s (α ++ List.replicate n (1 : ι → A)) = n.factorial • slots s α := by
  induction α generalizing s with
  | nil =>
    simp only [List.nil_append,slots_nil]
    exact slots_units s n (by simpa using h)
  | cons a α ih =>
    rw [List.cons_append,slots_cons,slots_cons,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [ih _ (by rw [Finset.card_erase_of_mem hi,h,List.length_cons];omega),mul_smul_comm]

end CanonicalRows
