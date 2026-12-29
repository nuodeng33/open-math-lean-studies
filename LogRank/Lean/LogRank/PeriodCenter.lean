module

public import LogRank.PeriodOrder

/-! Averaging over any sample slot used exactly once cancels the entire word. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Periods

open Finset Matrix Compression Moment
open scoped Classical
variable {A B I J G X Y : Type} [Fintype A] [Fintype B] [Fintype I] [Fintype J]
  [Fintype G] [Fintype X] [Fintype Y] {p q k t n : ℕ}


variable [Nonempty I]

def flip (a : A) : (A → I) × I ≃ (A → I) × I where
  toFun t := (Function.update t.1 a t.2,t.1 a)
  invFun t := (Function.update t.1 a t.2,t.1 a)
  left_inv t := by simp
  right_inv t := by simp

theorem slot_zero (a : A) (f : (A → I) → ℝ)
    (hz : ∀ t, ∑ i, f (Function.update t a i) = 0) : ∑ t, f t = 0 := by
  have h := Equiv.sum_comp (flip a) (fun t => f t.1)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at h
  simp only [flip,Equiv.coe_fn_mk,hz,sum_const_zero,sum_const,card_univ,nsmul_eq_mul,
    ← Finset.mul_sum] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (by positivity)

def lonely (w : Fin k → A) := ∃ a, ∃! r, w r = a

theorem lone_trace (M : I → Matrix J J ℝ) (hz : ∑ i, M i = 0)
    (w : Fin k → A) (hw : lonely w) :
    (∑ t : A → I, Matrix.trace (chain (M ∘ t) w)) = 0 := by
  obtain ⟨a,ha⟩ := hw
  apply slot_zero a
  intro t
  rw [← Matrix.trace_sum]
  have h : ∑ i, chain (M ∘ Function.update t a i) w = 0 := by
    refine chain_cancel (fun i => M ∘ Function.update t a i) a ?_ ?_ w ha
    · simpa only [Function.comp_apply,Function.update_self] using hz
    intro b hb i
    simp [hb]
  rw [h,Matrix.trace_zero]

end LogRank.Periods
