module

public import LogRank.ProjectionRows

/-! One large piece with sign margin of inverse square-root size. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.OrthogonalBound

open Finset Matrix LogRank.Positive SignTest
variable {X Y : Type} [Fintype X] [Fintype Y] {B R : ℕ}

theorem piece [Nonempty X] (f : X → Y → Bool) (hR : (bitMatrix f).rank ≤ R)
    (hb : 2*(R+1) ≤ B^2) : Piece f B 1 := by
  classical
  have hp : 0 < B := by
    by_contra! h
    have : B = 0 := by omega
    simp [this] at hb
  obtain ⟨P,he,ht⟩ := make (table f)
  have hc : 2*(∑ i, ∑ j, P i j ^ 2) ≤ (B:ℝ)^2 := by
    rw [ht]
    exact_mod_cast (Nat.mul_le_mul_left 2 ((table_rank f).trans
      (Nat.add_le_add_right hR 1))).trans hb
  obtain ⟨S,hS,hs⟩ := good (fun i => ∑ j, P i j ^ 2)
    (fun _ => sum_nonneg fun _ _ => sq_nonneg _) B hp hc
  let u := Real.sqrt (Fintype.card X)
  have hu : 0 < u := by unfold u; positivity
  have hu' : u^2 = (Fintype.card X:ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  let a := fun i : ↥S => fun j => u * P i.val j / (B:ℝ)
  let b := fun y : ↥(univ : Finset Y) => fun j => table f j y.val / u
  refine ⟨S,univ,?_,gramPair a b,⟨X,inferInstance,a,b,?_,?_,rfl⟩,?_⟩
  · rw [pow_one,card_univ,← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ hS
  · intro x
    unfold Ball a
    simp only [inv_pow,mul_pow,div_eq_mul_inv,← sum_mul,← mul_sum,hu']
    rw [← div_eq_mul_inv,div_le_iff₀ (by positivity),one_mul]
    exact hs x x.property
  · intro y
    have hv (j) : (table f j y.val)^2 = 1 := by
      cases h : f j y.val <;> norm_num [table,sign,h]
    simp only [Ball,b,div_pow,hv,sum_const,card_univ,nsmul_eq_mul,one_div,← div_eq_mul_inv]
    rw [div_le_iff₀ (by positivity),one_mul,hu']
  intro x y
  have hB : (B:ℝ) ≠ 0 := by positivity
  have hv : (B:ℝ)*gramPair a b x y = table f x.val y.val := by
    rw [← show (P*table f) x.val y.val = table f x.val y.val by rw [he],Matrix.mul_apply,gramPair,mul_sum]
    apply sum_congr rfl
    intro j _
    unfold a b
    field_simp
  rw [mul_left_comm, hv]
  change 1 ≤ sign (f x.val y.val)*sign (f x.val y.val)
  cases f x.val y.val <;> norm_num [sign]

end LogRank.OrthogonalBound
