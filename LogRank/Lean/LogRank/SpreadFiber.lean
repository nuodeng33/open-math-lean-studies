module

public import LogRank.SpreadMix

/-! Conditioning a finite law, including the convention on zero-probability fibers. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Spread

open Finset Real
open scoped Classical
variable {A B C D I G : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype I] [Fintype G]


def fiber (p : Law A) (F : A → B) (b : B) : Law A :=
  if h : 0 < (law p F).val b then
    ⟨fun a => (if F a = b then p.val a else 0) / (law p F).val b,
      fun a => div_nonneg (ite_nonneg (nn p a) le_rfl) h.le,by
        rw [← Finset.sum_div]
        exact div_self h.ne'⟩
  else p

variable {p : Law A} {F : A → B} {b : B}

theorem fiber_mul (p : Law A) (F : A → B) (b : B) (a : A) :
    (law p F).val b * (fiber p F b).val a = if F a = b then p.val a else 0 := by
  unfold fiber
  split
  next h => exact mul_div_cancel₀ _ h.ne'
  next h =>
    rw [le_antisymm (not_lt.mp h) (nn _ _),zero_mul]
    split
    next he =>
      subst b
      exact le_antisymm (nn _ _) (le_of_not_gt fun ha => h (law_pos p F ha))
    rfl

theorem fiber_at (hb : 0 < (law p F).val b) {a : A} (ha : 0 < (fiber p F b).val a) :
    F a = b ∧ 0 < p.val a := by
  have hs := mul_pos hb ha
  rw [fiber_mul] at hs
  split at hs
  next h => exact ⟨h,hs⟩
  exact (lt_irrefl _ hs).elim

theorem reassemble (p : Law A) (F : A → B) :
    mix (law p F) (fiber p F) = p := by
  apply Subtype.ext
  funext a
  change ∑ b, (law p F).val b * (fiber p F b).val a = p.val a
  simp [fiber_mul]

theorem integrated (p : Law A) (F : A → B) (q : A → Law C) :
    mix (law p F) (fun b => mix (fiber p F b) q) = mix p q := by
  apply law_ext
  intro f
  have hh := E_mix (law p F) (fiber p F) (fun a => E (q a) f)
  rw [reassemble] at hh
  simp only [E_mix]
  exact hh.symm

theorem E_fiber (p : Law A) (F : A → B) (g : B → A → ℝ) :
    E (law p F) (fun b => E (fiber p F b) (g b)) = E p (fun a => g (F a) a) := by
  simp only [E,Finset.mul_sum,← mul_assoc,fiber_mul]
  rw [sum_comm]
  simp [ite_mul]

end LogRank.Spread
