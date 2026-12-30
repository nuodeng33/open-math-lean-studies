module

public import LogRank.ForkBasics

/-! The conditional entropy of one summand controls the sum
of Euclidean norms along the addition fibres. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Fork

open Finset Real
open scoped Classical
open LogRank.Spread

variable {A G : Type} [Fintype A] [Fintype G] [AddCommGroup G]

private theorem weighted_exp (p : Law A) (f : A → ℝ) :
    exp (E p f) ≤ E p (fun x => exp (f x)) := by
  have h := E_le (p := p) (f := fun x => exp (E p f) * (f x - E p f + 1))
    (g := fun x => exp (f x)) (by
      intro x _
      apply (mul_le_mul_of_nonneg_left (add_one_le_exp (f x - E p f))
        (exp_pos _).le).trans_eq
      rw [← exp_add,add_sub_cancel])
  rw [E_mul,E_add,E_sub,E_const,E_const,sub_self,zero_add,mul_one] at h
  exact h

private theorem entropy_sq (p : Law A) :
    exp (-H p) ≤ ∑ x, (p.val x)^2 := by
  have he : -H p = E p (fun x => log (p.val x)) := by
    simp [H,Moment.entropy,E]
  rw [he]
  apply (weighted_exp p _).trans_eq
  apply sum_congr rfl
  intro x _
  rcases (nn p x).eq_or_lt with h|h
  · rw [← h,zero_mul,zero_pow (by decide : 2 ≠ 0)]
  change p.val x * exp (log (p.val x)) = _
  rw [exp_log h,sq]

private theorem edge_entry (ht : Binary G) (p q : Law G) (z x : G) :
    (plus p q).val z * (edge p q z).val x = p.val x * q.val (z+x) := by
  let F (v : G × G) := v.1+v.2
  have hi : Function.Injective (fun v : G × G => (F v,v.1)) := by
    rintro ⟨u,v⟩ ⟨u',v'⟩ h
    simp only [F,Prod.mk.injEq] at h
    obtain ⟨hs,rfl⟩ := h
    rw [add_left_cancel hs]
  have he : F (x,z+x) = z := by
    change x+(z+x) = z
    rw [add_comm z x,cancel2 ht]
  have hh := (joint_atom (pair p q) F Prod.fst (x,z+x)).trans
    (law_inj hi (pair p q) (x,z+x))
  rw [he] at hh
  exact hh

private theorem half_exp (a : ℝ) : exp (-(1/2)*a)^2 = exp (-a) := by
  rw [sq,← exp_add]
  congr 1
  ring

theorem collision (ht : Binary G) (p q : Law G) :
    exp (-(Fork.loss p q)/2) ≤
      ∑ z, Real.sqrt (∑ x, (p.val x * q.val (z+x))^2) := by
  have he : -(Fork.loss p q)/2 =
      E (plus p q) (fun z => -(1/2)*H (edge p q z)) := by
    rw [E_mul,edge_entropy,Fork.loss]
    ring
  rw [he]
  apply (weighted_exp (plus p q) _).trans
  apply sum_le_sum
  intro z _
  apply (sq_le_sq₀ (mul_nonneg (nn _ _) (exp_pos _).le) (sqrt_nonneg _)).mp
  rw [mul_pow,half_exp,Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
  apply (mul_le_mul_of_nonneg_left (entropy_sq (edge p q z)) (sq_nonneg _)).trans_eq
  rw [Finset.mul_sum]
  exact sum_congr rfl fun x _ => by rw [← mul_pow,edge_entry ht]

theorem collision_test (ht : Binary G) (p q : Law G) (u : G → ℝ) (w : G → G → ℝ)
    (he : ∀ z x, (p.val x * q.val (z+x))^2 ≤ u z ^ 2 * (w z x)^2) :
    exp (-(Fork.loss p q)) ≤ (∑ z, u z ^2) * ∑ z, ∑ x, (w z x)^2 := by
  have h : exp (-(Fork.loss p q)/2) ≤
      ∑ z, |u z| * Real.sqrt (∑ x, (w z x)^2) := by
    apply (collision ht p q).trans
    apply sum_le_sum
    intro z _
    rw [← Real.sqrt_sq_eq_abs,← Real.sqrt_mul (sq_nonneg _),Finset.mul_sum]
    exact Real.sqrt_le_sqrt (sum_le_sum fun x _ => he z x)
  have hs := (pow_le_pow_left₀ (exp_pos _).le h 2).trans
    (sum_mul_sq_le_sq_mul_sq univ (fun z => |u z|) (fun z => Real.sqrt (∑ x, (w z x)^2)))
  have hn (z) : 0 ≤ ∑ x, (w z x)^2 := sum_nonneg fun _ _ => sq_nonneg _
  rw [show -(Fork.loss p q)/2 = -(1/2)*Fork.loss p q by ring,half_exp] at hs
  simpa only [sq_abs,Real.sq_sqrt (hn _)] using hs

end LogRank.Fork
