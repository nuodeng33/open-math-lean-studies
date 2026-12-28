import SlopeRelation

open Finset
open scoped Classical
noncomputable section
namespace PoleSequence

open PowerSeries

variable {K : Type*} [Field K]

open Polynomial

namespace OrderFn
variable (g : OrderFn K)

theorem undisturbed [CharZero K] {i n : ℕ} (h : i ≠ n)
    {a : ℤ} {x : K} (hx : g.ge a (((i:K)-n)*x)) : g.ge a x := by
  intro h'
  have hne : (i:K)-n ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne h)
  have he := hx (mul_ne_zero hne h')
  rw [g.mul hne h',g.constants h,zero_add] at he
  exact he

/-- If some integral evaluation crosses below a level then
eventually all of them cross it. Interpolation has unit denominators. -/
theorem tail [CharZero K] {p : Polynomial K} {a : ℤ}
    (he : ∃ n : ℕ, ¬g.ge a (p.eval (n:K))) :
    ∃ N : ℕ, ∀ n ≥ N, ¬g.ge a (p.eval (n:K)) := by
  suffices ∀ m : ℕ, ∀ f : Polynomial K, f.natDegree = m →
      (∃ n : ℕ, ¬g.ge a (f.eval (n:K))) → ∃ N : ℕ, ∀ n ≥ N, ¬g.ge a (f.eval (n:K)) from
    this _ p rfl he
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro f hf hs
    obtain ⟨n,hn⟩ := hs
    by_cases hh : ∃ i : ℕ, g.ge a (f.eval (i:K))
    · obtain ⟨i,hi⟩ := hh
      obtain ⟨b,hb⟩ := X_sub_C_dvd_sub_C_eval (a := (i:K)) (p := f)
      have hbt (j : ℕ) : ((j:K)-i)*b.eval (j:K) = f.eval (j:K) - f.eval (i:K) := by
        have h := congrArg (Polynomial.eval (j:K)) hb
        rw [eval_mul,eval_sub,eval_sub,eval_X,eval_C,eval_C] at h
        exact h.symm
      have hx : ¬g.ge a (b.eval (n:K)) := by
        have hne : n ≠ i := by intro e;subst n;contradiction
        intro hn'
        have hm : g.ge 0 ((n:K)-i) := fun _ => (g.constants hne).ge
        have hz := g.times hm hn'
        rw [zero_add,hbt] at hz
        exact hn (by simpa using g.plus hz hi)
      have h₀ : b ≠ 0 := by intro hz;rw [hz,eval_zero] at hx;exact hx (g.ge_zero _)
      have hd := congrArg natDegree hb
      rw [natDegree_sub_C,hf,natDegree_mul (X_sub_C_ne_zero _) h₀,
        natDegree_X_sub_C] at hd
      obtain ⟨M,hM⟩ := ih b.natDegree (by omega) b rfl ⟨n,hx⟩
      refine ⟨M+i+1,?_⟩
      intro j hj hv
      apply hM j (by omega)
      apply g.undisturbed (by omega : j ≠ i)
      rw [hbt,sub_eq_add_neg]
      exact g.plus hv (g.minus hi)
    exact ⟨0,fun i _ hi => hh ⟨i,hi⟩⟩

theorem threshold [CharZero K] (p : Polynomial K) (hp : ∀ n : ℕ, g.ge 0 (p.eval (n:K))) :
    ∃ w : ℕ, (∀ n : ℕ, g.ge w (p.eval (n:K))) ∧ ((∃ n : ℕ, p.eval (n:K) ≠ 0) →
      ∃ N : ℕ, ∀ n ≥ N, p.eval (n:K) ≠ 0 ∧ g.ord (p.eval (n:K)) = w) := by
  by_cases h : ∃ n : ℕ, p.eval (n:K) ≠ 0
  · have hs : ∃ j : ℕ, ∃ n : ℕ, p.eval (n:K) ≠ 0 ∧ g.ord (p.eval (n:K)) = j := by
      obtain ⟨n,hn⟩ := h
      exact ⟨_,n,hn,(Int.toNat_of_nonneg (hp n hn)).symm⟩
    let w := Nat.find hs
    have hl (i : ℕ) : g.ge w (p.eval (i:K)) := by
      intro he
      have ha := Nat.find_min' hs
        ⟨i,he,(Int.toNat_of_nonneg (hp i he)).symm⟩
      exact (Int.ofNat_le.mpr ha).trans_eq (Int.toNat_of_nonneg (hp i he))
    refine ⟨w,hl,fun _ => ?_⟩
    obtain ⟨i,hi,hh⟩ := Nat.find_spec hs
    have hc : ¬g.ge ((w:ℤ)+1) (p.eval (i:K)) := fun h' => by
      have ht := h' hi
      change g.ord (p.eval (i:K)) = w at hh
      omega
    obtain ⟨N,hN⟩ := g.tail (p := p) ⟨i,hc⟩
    refine ⟨N,?_⟩
    intro n hn
    have n0 : p.eval (n:K) ≠ 0 := fun e => hN n hn (by rw [e];exact g.ge_zero _)
    exact ⟨n0,le_antisymm (by by_contra! hlt; exact hN n hn fun _ => hlt) (hl n n0)⟩
  exact ⟨0,by simpa using hp,fun e => (h e).elim⟩

end OrderFn

end PoleSequence
end
