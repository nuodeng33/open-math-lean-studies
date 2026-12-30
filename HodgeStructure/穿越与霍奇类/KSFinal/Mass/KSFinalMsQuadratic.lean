import KSFinalMsProduct

namespace KSFinal
noncomputable section
namespace Mass


open Standard
variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}

def inversePair (u : I→ℚ) : Tensors I 2 :=
  fun t => if t 0=t 1 then (u (t 0))⁻¹ else 0

theorem inversePair_move (u : I→ℚ) (i j : I) (t : Index I 2) :
    move i j (inversePair u) t =
      (if t 0=i ∧ t 1=j then (u j)⁻¹ else 0)+
      (if t 1=i ∧ t 0=j then (u j)⁻¹ else 0) := by
  rw [move_sum,Finset.sum_apply,Fin.sum_univ_two]
  simp only [put,inversePair,Function.update_self,Function.update_of_ne
    (by decide : (0:Fin 2)≠1),Function.update_of_ne (by decide : (1:Fin 2)≠0)]
  by_cases h : t 0=j <;> by_cases h' : t 1=j <;> simp [h,h',Ne.symm]

theorem inversePair_fixed (u : I→ℚ) (hu : ∀ i, u i≠0) : fixed u (inversePair u) := by
  intro i j
  funext t
  have he : u i*(u j)⁻¹*(u i)⁻¹=(u j)⁻¹ := by
    rw [mul_right_comm,mul_inv_cancel₀ (hu _),one_mul]
  rw [inversePair_move,Pi.smul_apply,smul_eq_mul,inversePair_move,mul_add,mul_ite,mul_ite,
    mul_zero,he,add_comm]
  simp only [and_comm]

omit [Fintype I] in
theorem inversePair_balanced (u : I→ℚ) : balanced 0 (inversePair u) := by
  intro t ht i
  have he : t 0=t 1 := Classical.byContradiction
    (fun h => ht (ite_eq_right h))
  have hh := occ_delta t i
  rw [Fin.sum_univ_two,he] at hh
  by_cases h : t 1=i <;> simp [delta,h] at hh <;> omega

omit [Fintype I] in
theorem inversePair_ne (u : I→ℚ) (hu : ∀ i, u i≠0) (k : I) : inversePair u≠0 := by
  intro hz
  have he := congrFun hz (fun _ => k)
  simp [inversePair,hu k] at he

omit [Fintype I] in
theorem attach_constant {a b : ℕ} (x : Tensors I a) (y : Tensors I b)
    (r s : ℕ) (hx : ∀ t, x t≠0 → ∀ i, occurrences t i=r)
    (hy : balanced s y) : balanced (r+s) (attach x y) := by
  intro t ht i
  have he : x (front t)*y (back t) ≠ 0 := ht
  rw [occ_parts (n:=a) (m:=b),hx _ (left_ne_zero_of_mul he)]
  rcases hy _ (right_ne_zero_of_mul he) i with h|h
  · rw [h];exact Or.inl rfl
  rw [h];exact Or.inr (Nat.add_assoc _ _ _).symm

end Mass
end
end KSFinal
