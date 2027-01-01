module

public import LogRank.Slalom

/-! The symmetric power converts an arbitrary prescribed direction into a nearly maximal one. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Slalom

open Finset Matrix Jet Moment Compression
open scoped Classical

open Match (shuffle av)
variable {H L Z : Type} [Fintype H] [Fintype L] [Fintype Z] {k : ℕ}
    {v z : H → ℝ} {Q : Matrix Z (H × L) ℝ}

def position (v z : H → ℝ) (i : Fin (k+1)) (x : Word H (k+1)) :=
  ∏ j, if i=j then z (x j) else v (x j)

omit [Fintype H] in
theorem position_zero (v z : H → ℝ) (x : Word H (k+1)) :
    position v z 0 x = z (x 0) * mono v k (Match.tail x) := by
  have hs (j : Fin k) : (0:Fin (k+1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
  simp [position, Fin.prod_univ_succ, mono, Match.tail, hs]

omit [Fintype H] in
theorem position_perm (v z : H → ℝ) (x : Word H (k+1)) (σ : Equiv.Perm (Fin (k+1))) :
    position v z 0 (x ∘ σ) = position v z (σ 0) x := by
  conv_rhs =>
    unfold position
    rw [← Equiv.prod_comp σ]
  simp [position]

omit [Fintype H] in
theorem shuffle_position (v z : H → ℝ) (x : Word H (k+1)) :
    shuffle (position v z 0) x = av (fun i => position v z i x) := by
  rw [Match.shuffle_head]
  refine Match.av_congr fun i => ?_
  simp only [position_zero, Match.cons_zero, Match.tail_cons, Match.shuffle_smul]
  have he : shuffle (mono v k) = mono v k := by
    apply Match.shuffle_invariant
    intro l σ
    exact Equiv.prod_comp σ (fun j => v (l j))
  have hp := position_perm v z x (Equiv.swap 0 i)
  rw [position_zero, Equiv.swap_apply_left, Function.comp_apply, Equiv.swap_apply_left] at hp
  rw [he]
  exact hp

theorem position_inner (hv : en v = 1) (z : H → ℝ) (i : Fin (k+1)) :
    position v z 0 ⬝ᵥ position v z i =
     if i=0 then en z else (v ⬝ᵥ z)^2 := by
  let f (j : Fin (k+1)) (a : H) :=
    (if 0=j then z a else v a) * (if i=j then z a else v a)
  have hh : position v z 0 ⬝ᵥ position v z i = ∏ j, ∑ a, f j a := by
    rw [dotProduct, Fintype.prod_sum]
    simp only [position, ← prod_mul_distrib, f]
  rw [hh]
  by_cases hi : i = 0
  · subst i
    have hs (j : Fin k) : (0:Fin (k+1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
    have hv' : ∑ a, v a * v a = 1 := hv
    simp [f, Fin.prod_univ_succ, hs, hv', en, dotProduct]
  have he (j : Fin (k+1)) :
      (∑ a, f j a) = (if 0=j then v ⬝ᵥ z else 1) * (if i=j then v ⬝ᵥ z else 1) := by
    by_cases hj : 0=j
    · subst j
      simp [f,hi,dotProduct,mul_comm]
    by_cases hj' : i=j
    · subst j
      simp [f,hj,dotProduct]
    simp only [f,hj,hj',ite_false,one_mul]
    exact hv
  simp only [he, prod_mul_distrib]
  rw [Fintype.prod_ite_eq 0 (fun _ => v ⬝ᵥ z), Fintype.prod_ite_eq i (fun _ => v ⬝ᵥ z),
     ite_eq_right hi,sq]

theorem shuffle_position_en (hv : en v = 1) (z : H → ℝ) (k : ℕ) :
    en (shuffle (position v z (0 : Fin (k+1)))) =
       (en z + k * (v ⬝ᵥ z)^2) / ((k:ℝ)+1) := by
  let F := position v z (0 : Fin (k+1))
  have hi : shuffle (shuffle F) = shuffle F :=
    Match.shuffle_invariant _ fun x σ => Match.shuffle_perm F x σ
  rw [en, Match.shuffle_pair, hi]
  unfold F
  rw [dotProduct]
  simp_rw [shuffle_position]
  rw [Match.sum_av]
  change av (fun i : Fin (k+1) => position v z 0 ⬝ᵥ position v z i) = _
  simp [position_inner hv, av, Fin.sum_univ_succ,div_eq_inv_mul]

end LogRank.Slalom
