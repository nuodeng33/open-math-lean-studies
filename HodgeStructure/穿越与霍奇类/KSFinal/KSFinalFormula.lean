import KSFinalWords

open CliffordAlgebra
namespace KSFinal
noncomputable section

variable {K M N : Type*} [Field K]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  {Q : QuadraticForm K M} {Q' : QuadraticForm K N}


variable [Invertible (2 : K)]

theorem embed_ιMulti (Q : QuadraticForm K M) (j : ℕ) (v : Fin j → M) :
    embedAlt Q j (exteriorPower.ιMulti K j v) = altWord Q j v := rfl

theorem alternating_formula [FiniteDimensional K M] (Q : QuadraticForm K M)
    (j : ℕ) (v : Fin j → M) :
    j.factorial • embedAlt Q j (exteriorPower.ιMulti K j v) =
       ∑ σ : Equiv.Perm (Fin j), σ.sign • (List.ofFn fun i => ι Q (v (σ i))).prod := by
  have h := DFunLike.congr_fun (alternate_word Q j) v
  simpa only [MultilinearMap.alternatization_apply, MultilinearMap.domDomCongr_apply, word_val,
    smul_apply, embed_ιMulti] using h.symm

theorem normalized_formula [FiniteDimensional K M] [CharZero K] (Q : QuadraticForm K M)
    (j : ℕ) (v : Fin j → M) :
    embedAlt Q j (exteriorPower.ιMulti K j v) =
       (j.factorial : K)⁻¹ •
       ∑ σ : Equiv.Perm (Fin j), σ.sign • (List.ofFn fun i => ι Q (v (σ i))).prod := by
  have hn : (j.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [← alternating_formula, ← Nat.cast_smul_eq_nsmul K, inv_smul_smul₀ hn]

/-- The exact antisymmetrized Clifford tensor on the even regular module. -/
theorem observe_formula [FiniteDimensional K M] [CharZero K] (Q : QuadraticForm K M)
    (u : M) (j : ℕ) (v : Fin j → M) (x : even Q) :
    (observe Q u j (exteriorPower.ιMulti K j v) x).val =
      ((j.factorial : K)⁻¹ • ∑ σ : Equiv.Perm (Fin j),
       σ.sign • (List.ofFn fun i => ι Q (v (σ i))).prod) * x.val * rightLetter Q u j := by
  rw [observe_val, normalized_formula]

theorem degree_one (Q : QuadraticForm K M) (u v : M) (x : even Q) :
    (observe Q u 1 (exteriorPower.ιMulti K 1 (fun _ => v)) x).val =
      ι Q v * x.val * ι Q u := by
  rw [observe_val]
  have h : embedAlt Q 1 (exteriorPower.ιMulti K 1 (fun _ => v)) = ι Q v := by
    rw [embed_ιMulti, ← word_orthogonal Q (fun _ : Fin 1 => v)
        (fun i j hij => (hij (Subsingleton.elim i j)).elim), word_val]
    simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
  rw [h, rightLetter, ite_eq_right (by decide : ((1 : ℕ) : ZMod 2) ≠ 0)]

end
end KSFinal
