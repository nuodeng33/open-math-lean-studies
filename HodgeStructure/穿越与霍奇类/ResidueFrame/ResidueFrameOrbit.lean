import ResidueFrameBidiag

namespace ResidueFrame

variable {k a : ℕ} {K : Type*} [Field K] {c : Fin k → K}

theorem diagonal_forced (hc : Function.Injective c) (A : Square k K)
    (hh : block c * A=A * block c) (hz : ∀ i j : Fin k, i.val ≤ j.val → A i j=0) :
    A=0 := by
  have h (n : ℕ) (i j : Fin k) (he : i.val ≤ j.val+n) : A i j=0 := by
    induction n generalizing i j with
    | zero => exact hz _ _ (by omega)
    | succ n ih =>
      by_cases hle : i.val≤j.val
      · exact hz i j hle
      have eq := congrArg (fun M : Square k K => M i j) hh
      rw [block_left,block_right] at eq
      have e₁ : (∑ l : Fin k, if l.val+1=i.val then A l j else 0)=0 := by
        apply Finset.sum_eq_zero
        intro l _
        split
        · exact ih l j (by omega)
        · rfl
      have e₂ : (∑ l : Fin k, if j.val+1=l.val then A i l else 0)=0 := by
        apply Finset.sum_eq_zero
        intro l _
        split
        · exact ih i l (by omega)
        · rfl
      rw [e₁,e₂,add_zero,add_zero,mul_comm (A i j)] at eq
      have hd : c i≠c j := fun e => hle (le_of_eq (congrArg Fin.val (hc e)))
      exact (mul_eq_zero.mp (show (c i-c j)*A i j=0 by rw [sub_mul,eq,sub_self])).resolve_left
        (sub_ne_zero.mpr hd)
  ext i j
  exact h k i j (by omega)

theorem orbit_id (hc : Function.Injective c) (hp : ∀ i, c i ^ a=1) :
    block c ^ a=1 := by
  apply sub_eq_zero.mp
  apply diagonal_forced hc
  · rw [mul_sub,sub_mul,mul_one,one_mul,← pow_succ,← pow_succ']
  · intro i j h
    rw [Matrix.sub_apply]
    rcases h.eq_or_lt with e|e
    · have := Fin.ext e
      subst j
      rw [diag_pow,hp]
      simp
    · simp [lower_zero c a i j e,show i≠j by omega]

theorem orbit_off (hc : Function.Injective c) (hp : ∀ i, c i ^ a=1)
    {i j : Fin k} (hne : i≠j) : (block c ^ a) i j=0 := by
  simp [orbit_id hc hp,hne]

end ResidueFrame
