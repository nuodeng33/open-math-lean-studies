import KSFinalIdentify

namespace KSFinal
noncomputable section

variable {K A I : Type*} [Field K] [Ring A] [Algebra K A]

namespace Triple

abbrev Block (A : Type*) := Matrix (Fin 3) (Fin 3) A

/-- Three copies of an arbitrary associative algebra with a trace. -/
def trace (L : A →ₗ[K] K) : Block A →ₗ[K] K :=
  L.comp (Matrix.traceLinearMap (Fin 3) K A)

theorem trace_val (L : A →ₗ[K] K) (X : Block A) :
    trace L X = ∑ i, L (X i i) := by
  change L (∑ i, X i i) = _
  rw [map_sum]

theorem trace_cyclic (L : A →ₗ[K] K) (hL : ∀ x y, L (x*y)=L (y*x)) (X Y : Block A) :
    trace L (X*Y) = trace L (Y*X) := by
  simp only [trace_val, Matrix.mul_apply,map_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => hL _ _

theorem trace_one (L : A →ₗ[K] K) : trace L 1 = 3*L 1 := by
  rw [trace_val]
  simp only [Matrix.one_apply_eq,Finset.sum_const,Finset.card_univ,Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul K,smul_eq_mul]
  norm_num

def adj (J : Adjoint K A) : Adjoint K (Block A) where
  ρ :=
    { toFun := fun X => Matrix.of (fun i j => J.ρ (X j i))
      map_add' := fun X Y => by
        ext i j
        simp only [Matrix.of_apply,Matrix.add_apply,map_add]
      map_smul' := fun c X => by
        ext i j
        simp only [RingHom.id_apply,Matrix.of_apply,Matrix.smul_apply,map_smul] }
  involutive X := by
    ext i j
    exact J.involutive (X i j)
  reverse X Y := by
    ext i j
    change J.ρ ((X*Y) j i) = _
    rw [Matrix.mul_apply, map_sum, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun _ _ => J.reverse _ _

theorem adj_entry (J : Adjoint K A) (X : Block A) (i j : Fin 3) :
    (adj J).ρ X i j = J.ρ (X j i) := rfl

theorem adj_trace (J : Adjoint K A) (L : A →ₗ[K] K) (hJ : ∀ x, L (J.ρ x) = L x)
    (X : Block A) : trace L ((adj J).ρ X) = trace L X := by
  simp only [trace_val,adj_entry,hJ]

def flipLast (x : A) (i : Fin 3) := if i = 2 then -x else x

theorem flipped_sq (x : A) (i : Fin 3) : flipLast x i * flipLast x i = x*x := by
  unfold flipLast
  split <;> simp

/-- Two positive and one negative copy, preserving every relation. -/
def amplify (F : Family K I A) : Family K I (Block A) where
  E i := Matrix.diagonal (flipLast (F.E i))
  ν := F.ν
  nz := F.nz
  sq i := by
    rw [Matrix.diagonal_mul_diagonal]
    ext a b
    by_cases he : a=b <;>
      simp [he,flipped_sq,F.sq]
  anti i j hij := by
    rw [Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
    ext a b
    by_cases he : a=b
    · subst b
      simp only [Matrix.diagonal_apply_eq, Matrix.neg_apply,flipLast]
      split <;> simp [F.anti i j hij]
    · simp [he]

theorem adj_fixed (F : Family K I A) (J : Adjoint K A)
    (h : ∀ i, J.ρ (F.E i) = F.E i) (i : I) :
    (adj J).ρ ((amplify F).E i) = (amplify F).E i := by
  ext a b
  rw [adj_entry]
  change J.ρ (Matrix.diagonal _ b a) = Matrix.diagonal _ a b
  by_cases he : a=b
  · subst b
    rw [Matrix.diagonal_apply_eq,flipLast]
    split <;> simp [h]
  · simp [he,Ne.symm he]

end Triple
end
end KSFinal
