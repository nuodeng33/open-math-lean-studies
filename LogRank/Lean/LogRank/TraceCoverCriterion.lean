module

public import LogRank.TraceCoverTests

/-! The original conjecture is equivalent to a test permitting local affine error or a variable-length code on every list, in either orientation. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.TraceCover

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q n r k h d m u l g a : ℕ}
open Angle Real
variable [Fintype X] [Fintype Y] [Fintype Z]
variable {t b c : ℝ} {f : X → Y → Bool} {z : X → Z → ℝ}

theorem local_of_rich (h : Rich u f) : Local u f := by
  obtain ⟨a,z,ha,hz,hp⟩ := h
  refine ⟨a,z,fun l => Or.inl ⟨0,⊤,z ∘ l,?_,fun _ => Submodule.mem_top,?_⟩,hp⟩
  · simpa using ha
  simp only [sub_zero,sub_self,zero_dotProduct,mul_zero,add_zero]
  have hh : (∑ i, fair (Cube u) i * ((z ∘ l) i ⬝ᵥ (z ∘ l) i)) ≤ (u:ℝ) := by
    apply le_trans _ (show (∑ i, fair (Cube u) i * (u:ℝ)) ≤ (u:ℝ) by
      rw [← Finset.sum_mul,(fair_law _).2,one_mul])
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hz (l i)) ((fair_law _).1 i)
  push_cast
  linarith only [mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 40*(u:ℝ))]

theorem local_protocol (hu : 32 ≤ u) (hr : height (bitMatrix f).rank ≤ u)
    (h : ∀ l : Side u → X, ∀ w : Side u → Y, let g := fun i j => f (l i) (w j)
      Local u g ∨ Local u (Function.swap g)) :
    Computes f (2^21*u^7) := by
  exact protocol hu hr fun l w => (h l w).imp (Local.fits (by omega)) (Local.fits (by omega))

def Criterion : Prop :=
  ∃ A p : ℕ, 32 ≤ A ∧ 0 < p ∧
    ∀ (r : ℕ) (f : Side (A*height r^p) → Side (A*height r^p) → Bool),
    (bitMatrix f).rank ≤ r →
    Local (A*height r^p) f ∨ Local (A*height r^p) (Function.swap f)

theorem claim_iff : Claim ↔ Criterion := by
  constructor
  · intro h
    obtain ⟨A,p,ha,hp,he⟩ := criterion_of_claim h
    exact ⟨A,p,ha,hp,fun r f hr => (he r f hr).imp local_of_rich local_of_rich⟩
  rintro ⟨A,p,ha,hp,he⟩
  apply claim_iff_polyCost.mpr
  refine ⟨2^21*A^7,p*7,fun X Y _ _ f => ?_⟩
  let r := (bitMatrix f).rank
  let u := A*height r^p
  have hu : 32 ≤ u := ha.trans (Nat.le_mul_of_pos_right _ (by have := height_pos r; positivity))
  have hr : height r ≤ u := by
    apply le_trans _ (Nat.le_mul_of_pos_left _ (by omega : 0 < A))
    simpa only [pow_one] using Nat.pow_le_pow_right (height_pos r) hp
  have hh := local_protocol (f := f) hu hr (fun l v => he r _ (rank_pullInputs f l v))
  unfold u r at hh
  rwa [mul_pow,← pow_mul,← Nat.mul_assoc] at hh

end LogRank.TraceCover
