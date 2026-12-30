module

public import LogRank.DyadEntropy

/-! Finite conditioning is closed under any further split of a
positive event. No full-support assumption is made. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Dyad

open Finset Real Spread
open scoped Classical

variable {A B C D G I : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype G] [Fintype I]

def weight (p : Law A) (S : Finset A) :=
  ∑ a, if a ∈ S then p.val a else 0

def within (p : Law A) (S : Finset A) : Law A :=
  if h : 0 < weight p S then
    ⟨fun a => (if a ∈ S then p.val a else 0)/weight p S,
      fun a => div_nonneg (ite_nonneg (nn p a) le_rfl) h.le,by
        rw [← Finset.sum_div]
        exact div_self h.ne'⟩
  else p

variable {p : Law A} {S : Finset A}

theorem weight_univ (p : Law A) : weight p univ = 1 := by
  simp only [weight,mem_univ,ite_true,total]

theorem weight_le_one (p : Law A) (S : Finset A) : weight p S ≤ 1 := by
  apply le_trans _ (total p).le
  exact sum_le_sum fun a _ => by split; exact le_rfl; exact nn p a

theorem within_mul (h : 0 < weight p S) (a : A) :
    weight p S * (within p S).val a = if a ∈ S then p.val a else 0 := by
  rw [within,dite_eq_left h]
  exact mul_div_cancel₀ _ h.ne'

theorem within_pos (h : 0 < weight p S) {a : A} (ha : a ∈ S) (hp : 0 < p.val a) :
    0 < (within p S).val a := by
  apply pos_of_mul_pos_right _ h.le
  rwa [within_mul h,ite_eq_left ha]

theorem weight_split (h : 0 < weight p S) (F : A → B) (b : B) :
    weight p (S.filter fun a => F a = b) = weight p S * (law (within p S) F).val b := by
  rw [weight]
  simp only [law,mem_filter,Finset.mul_sum]
  apply sum_congr rfl
  intro a _
  by_cases he : F a = b
  · simp only [he,and_true,ite_true,within_mul h]
  simp [he]

theorem within_split (h : 0 < weight p S) (F : A → B) {b : B}
    (hb : 0 < (law (within p S) F).val b) :
    within p (S.filter fun a => F a = b) = fiber (within p S) F b := by
  have hw : 0 < weight p (S.filter fun a => F a = b) :=
    (weight_split h F b).symm ▸ mul_pos h hb
  apply Subtype.ext
  funext a
  apply mul_left_cancel₀ hw.ne'
  rw [within_mul hw,weight_split h F b,mul_assoc,fiber_mul]
  simp only [mem_filter]
  by_cases he : F a = b
  · simp only [he,and_true,ite_true,within_mul h]
  simp [he]

end LogRank.Dyad
