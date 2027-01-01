import SevenNil
import Mathlib.Algebra.TrivSqZeroExt.Basic

namespace KSSeven

open TrivSqZeroExt

theorem step_prod {R : Type} [CommRing R] (xs : List R) (k : ℕ) :
    let inc := inlHom R R
    let ys := inr 1 :: xs.map inc
    (k : TrivSqZeroExt R R) * ys.prod = inr ((k : R) * xs.prod) := by
  dsimp only
  rw [List.prod_cons, ← map_list_prod]
  change (k : TrivSqZeroExt R R) * (inr 1 * inl xs.prod) = _
  rw [← map_natCast (inlHom R R) k]
  change inl (k:R) * (inr 1 * inl xs.prod) = _
  rw [mul_comm (inr (1:R)),inl_mul_inr,inl_mul_inr]
  simp

theorem scaled (m : ℕ) :
    ∃ (R : Type) (_ : CommRing R) (xs : List R), xs.length = m ∧
      (∀ x ∈ xs, x*x = 0) ∧ (∀ k : ℕ, 0 < k → (k : R)*xs.prod ≠ 0) := by
  induction m with
  | zero =>
    refine ⟨ℤ,inferInstance,[],rfl,by simp,?_⟩
    intro k hk
    simp [hk.ne']
  | succ m ih =>
    obtain ⟨R,inst,xs,hl,hq,hp⟩ := ih
    let inc := inlHom R R
    refine ⟨TrivSqZeroExt R R,inferInstance,inr 1 :: xs.map inc,by simp [hl],?_,?_⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl|ha
      · exact inr_mul_inr R _ _
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
      rw [← map_mul, hq x hx, map_zero]
    · intro k hk
      rw [step_prod xs k]
      exact fun h => hp k hk (congrArg snd h)

theorem exact_power (m : ℕ) :
    ∃ (R : Type) (_ : CommRing R) (xs : List R), xs.length = m ∧
      (∀ x ∈ xs, x*x = 0) ∧
      let z := (xs.map (1 + ·)).prod - 1
      z^m ≠ 0 ∧ z^(m+1) = 0 := by
  obtain ⟨R,inst,xs,hl,hq,hp⟩ := scaled m
  refine ⟨R,inst,xs,hl,hq,?_⟩
  obtain ⟨hzero,hfull⟩ := nil_layers xs hq
  dsimp only
  rw [← surplus_formula,add_sub_cancel_left,← hl,hfull]
  exact ⟨hp _ (Nat.factorial_pos _),hzero⟩

end KSSeven