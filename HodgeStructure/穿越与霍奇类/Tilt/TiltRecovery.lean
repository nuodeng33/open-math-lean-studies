import TiltSharp

namespace TiltChoice
open Matrix Finset
noncomputable section
variable {n : ℕ} {M : ℤ} {Q : Matrix (Fin n) (Fin n) ℤ}

theorem discrete_value (Q : Matrix (Fin n) (Fin n) ℤ) (M : ℤ) :
    ∃ z : ℤ, cost (atReal Q) (radix n M) = z := by
  refine ⟨(fun i : Fin n => M^i.val) ⬝ᵥ Q *ᵥ (fun i => M^i.val), ?_⟩
  simp only [cost, dotProduct, Matrix.mulVec, atReal, Matrix.map_apply,
    radix, Int.cast_sum,Int.cast_mul,Int.cast_pow]

theorem at_base (ha : Around (atReal Q) (radix n M)) : 0 ≤ cost (atReal Q) (radix n M) := by
  obtain ⟨d,hd,h⟩ := ha 0
  simpa using h 0 (by simpa using hd)

theorem one_value (hm : M ≠ 0) (hs : (atReal Q).IsSymm)
    (ha : Around (atReal Q) (radix n M)) (he : cost (atReal Q) (radix n M) < 1)
    (ht : Q.trace < M^2+1) : Q = 0 := by
  apply rigidity hm hs ha _ ht
  have hp := at_base ha
  obtain ⟨z,hz⟩ := discrete_value Q M
  rw [hz] at hp he ⊢
  have hn : 0 ≤ z := by exact_mod_cast hp
  have hl : z < 1 := by exact_mod_cast he
  have h : z = 0 := by omega
  simp [h]

variable {W : Type*} [Fintype W]

theorem physical (hm : M ≠ 0) {o : Fin n} {P T : Fin n → Matrix W W ℝ} {b D : ℝ}
    (hd : 0 < D) (hQ : atReal Q = D • shape (switch o P) T b (signs o))
    (ha : positiveNear o P T b (radix n M))
    (he : D * (Matrix.trace (recombine (switch o P) (radix n M) *
          recombine T (radix n M)) - b * (∑ i, signs o i * (radix n M i)^2)) < 1)
    (ht : Q.trace < M^2+1) (z : Fin n → ℝ) :
    Matrix.trace (recombine (switch o P) z * recombine T z) =
      b * (∑ i, signs o i * (z i)^2) := by
  let A := shape (switch o P) T b (signs o)
  have hc (v) : cost (atReal Q) v = D * cost A v := by
    rw [hQ]
    unfold cost A
    rw [Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul]
  have hs : (atReal Q).IsSymm := by
    rw [hQ]
    exact (symmetric _ _ _ _).smul _
  have hdir : Around (atReal Q) (radix n M) := by
    intro v
    obtain ⟨d,hp,h⟩ := near ha v
    refine ⟨d,hp,fun t he' => ?_⟩
    rw [hc]
    exact mul_nonneg hd.le (h t he')
  rw [← cost_trace, ← hc] at he
  have hz := one_value hm hs hdir he ht
  have h := hc z
  rw [hz] at h
  have hg : 0 = D * cost A z := by simpa [cost,atReal] using h
  have hb := (mul_eq_zero.mp hg.symm).resolve_left hd.ne'
  exact sub_eq_zero.mp ((cost_trace _ _ _ _ z).symm.trans hb)

end
end TiltChoice
