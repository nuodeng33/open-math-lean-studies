module

public import LogRank.GreedyClean
public import LogRank.SparseStable
public import LogRank.DiluteCriterion

/-!
Positive rectangle decompositions tested against arbitrary signed
scores. The dual formulation handles repeated products without
enumerating rectangles or rounding their coefficients.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Positive

open Finset
variable {X Y I : Type} {u v w : X → Y → ℝ} {a b c : ℝ}

def box (w : X → Y → ℝ) (S : Finset X) (T : Finset Y) : ℝ :=
  ∑ x ∈ S, ∑ y ∈ T, w x y

/-- A bound on the total weight of a positive rectangle sum,
expressed by its action on signed scores. -/
def Cost (u : X → Y → ℝ) (a : ℝ) : Prop :=
  ∀ (w : X → Y → ℝ) (B : ℝ), 0 ≤ B → (∀ S T, box w S T ≤ B) →
    ∀ S T, box (u*w) S T ≤ a*B

theorem box_add (u v : X → Y → ℝ) (S : Finset X) (T : Finset Y) :
    box (u+v) S T = box u S T + box v S T := by
  simp only [box,Pi.add_apply,sum_add_distrib]

theorem box_sum (u : I → X → Y → ℝ) (J : Finset I) (S : Finset X) (T : Finset Y) :
    box (∑ i ∈ J, u i) S T = ∑ i ∈ J, box (u i) S T := by
  classical
  induction J using Finset.induction_on with
  | empty => simp [box]
  | @insert i J hi ih =>
    rw [sum_insert hi,sum_insert hi,box_add,ih]

theorem Cost.one : Cost (1 : X → Y → ℝ) 1 := by
  intro w B _ h S T
  rw [one_mul,one_mul]
  exact h S T

theorem Cost.mono (hu : Cost u a) (h : a ≤ b) : Cost u b :=
  fun w B hb hB S T => (hu w B hb hB S T).trans (mul_le_mul_of_nonneg_right h hb)

theorem Cost.add (hu : Cost u a) (hv : Cost v b) : Cost (u+v) (a+b) := by
  intro w B hb hB S T
  rw [add_mul,box_add,add_mul]
  exact add_le_add (hu w B hb hB S T) (hv w B hb hB S T)

theorem Cost.product (hu : Cost u a) (hv : Cost v b) (hb : 0 ≤ b) :
    Cost (u*v) (a*b) := by
  intro w B hB hh S T
  rw [mul_assoc,mul_assoc]
  exact hu _ _ (mul_nonneg hb hB) (hv _ _ hB hh) _ _

theorem Cost.power (hu : Cost u a) (ha : 0 ≤ a) (n : ℕ) : Cost (u^n) (a^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; exact Cost.one
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.product hu ha

theorem Cost.total (u : I → X → Y → ℝ) (J : Finset I)
    (h : ∀ i ∈ J, Cost (u i) a) : Cost (∑ i ∈ J, u i) (J.card*a) := by
  intro w B hB hh S T
  rw [sum_mul,box_sum,mul_assoc]
  exact (sum_le_sum (fun i hi => h i hi w B hB hh S T)).trans_eq (by
    rw [sum_const,nsmul_eq_mul])

theorem positive_selection {T : Type} (I : Finset T) (c z : T → ℝ) {A : ℝ}
    (hc : ∀ i ∈ I, 0 ≤ c i) (ha : ∀ i ∈ I, c i ≤ A) :
    ∃ J ⊆ I, (∑ i ∈ I, c i * z i) ≤ A * ∑ i ∈ J, z i := by
  classical
  refine ⟨I.filter (fun i => 0 ≤ z i),filter_subset _ _,?_⟩
  rw [sum_filter,mul_sum]
  refine sum_le_sum fun i hi => ?_
  split
  next h => exact mul_le_mul_of_nonneg_right (ha i hi) h
  next h =>
    rw [mul_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (hc _ hi) (le_of_not_ge h)

theorem Cost.separable (p : X → ℝ) (q : Y → ℝ) (hp : ∀ x, 0 ≤ p x) (hq : ∀ y, 0 ≤ q y)
    (h : ∀ x y, p x * q y ≤ a) (ha : 0 ≤ a) :
    Cost (fun x y => p x * q y) a := by
  intro w B hB hh S T
  by_cases hs : S.Nonempty
  case neg => rw [not_nonempty_iff_eq_empty.mp hs]; simpa [box] using mul_nonneg ha hB
  by_cases ht : T.Nonempty
  case neg => rw [not_nonempty_iff_eq_empty.mp ht]; simpa [box] using mul_nonneg ha hB
  obtain ⟨x,_,hx⟩ := S.exists_max_image p hs
  obtain ⟨y,_,hy⟩ := T.exists_max_image q ht
  obtain ⟨U,_,hu⟩ := positive_selection S p (fun i => ∑ j ∈ T, q j*w i j)
    (fun i _ => hp i) hx
  obtain ⟨V,_,hv⟩ := positive_selection T q (fun j => ∑ i ∈ U, w i j)
    (fun j _ => hq j) hy
  simp only [box,Pi.mul_apply,mul_assoc,← mul_sum]
  apply hu.trans
  rw [sum_comm]
  simp_rw [← mul_sum]
  apply (mul_le_mul_of_nonneg_left hv (hp x)).trans
  rw [← mul_assoc,sum_comm]
  exact (mul_le_mul_of_nonneg_left (hh U V) (mul_nonneg (hp x) (hq y))).trans
    (mul_le_mul_of_nonneg_right (h x y) hB)

theorem Cost.extract [Fintype X] [Fintype Y] (h : Cost u a) (w : X → Y → ℝ) :
    ∃ S T, box (u*w) univ univ ≤ a * box w S T := by
  classical
  obtain ⟨p,_,hp⟩ := (univ : Finset (Finset X × Finset Y)).exists_max_image
    (fun p => box w p.1 p.2) univ_nonempty
  have hu (S T) : box w S T ≤ box w p.1 p.2 := hp (S,T) (mem_univ _)
  exact ⟨p.1,p.2,h w _ (by simpa [box] using hu ∅ ∅) hu _ _⟩

end LogRank.Positive
