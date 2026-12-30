import RailGrid

namespace QuiverTransport
open Module Finset
noncomputable section

variable {α : Type*} {n r : ℕ} {f d : α → ℕ}

theorem same_value (hd : ∀ v, d v ≤ n) {u : ℕ → α}
    (hw : ∀ j, Wins n f d j (u j)) (j : ℕ) :
    line n f d (j+1) (u (j+1)) = line n f d (j+1) (u j) :=
  le_antisymm (ends hd (hw j) _).2.1 (ends hd (hw (j+1)) _).1

theorem integral {a b : α} (hd : ∀ v, d v ≤ n) (hf : ∀ v, f v ≤ f a)
    (hz : f b = 0) (he : d b = 0) (hr : ∀ v, f v ≤ r * d v)
    {u : ℕ → α} (hw : ∀ j, Wins n f d j (u j)) :
    ∑ j ∈ range (r * n.factorial), d (u j) = n.factorial * f a := by
  let N := r * n.factorial
  let L := fun j => line n f d j (u j)
  have h0 : L 0 = (n.factorial : ℤ) * f a := by
    have h := (ends hd (hw 0) a).1
    simp only [line, Nat.cast_zero, zero_mul, sub_zero] at h
    simp only [L,line,Nat.cast_zero,zero_mul,sub_zero]
    exact le_antisymm (mul_le_mul_of_nonneg_left (by exact_mod_cast hf _) (by positivity)) h
  have hN : L N = 0 := by
    have h := (ends hd (hw N) b).1
    simp only [line,hz,he,Nat.cast_zero,mul_zero,sub_zero] at h
    refine le_antisymm (sub_nonpos.mpr ?_) h
    have hv : (f (u N) : ℤ) ≤ (r : ℤ) * d (u N) := by exact_mod_cast hr _
    have h' := mul_le_mul_of_nonneg_left hv (show (0 : ℤ) ≤ n.factorial by positivity)
    unfold N
    push_cast
    refine h'.trans_eq ?_
    ring
  have step (j : ℕ) : L (j+1) - L j = - (d (u j) : ℤ) := by
    dsimp [L]
    rw [same_value hd hw]
    simp only [line,Nat.cast_add,Nat.cast_one]
    ring
  have heq := Finset.sum_range_sub L N
  simp only [step,Finset.sum_neg_distrib,h0,hN,zero_sub,neg_inj] at heq
  exact_mod_cast heq

end
end QuiverTransport
