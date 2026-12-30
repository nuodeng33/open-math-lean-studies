module

public import LogRank.DyadProjection

/-! The zero-distance law returned by the entropic inverse theorem
identifies a subgroup and controls the full entropy in its quotient. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Dyad

open Finset Real Spread
open scoped Classical

variable {A B C D G I : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype G] [Fintype I]

variable [AddCommGroup G]

def periods (q : Law G) : AddSubgroup G where
  carrier := {u | ∀ x, q.val (u+x) = q.val x}
  zero_mem' := fun x => by rw [zero_add]
  add_mem' := fun {a b} ha hb x => by rw [add_assoc,ha,hb]
  neg_mem' := fun {a} ha x => by simpa only [add_neg_cancel_left] using (ha (-a+x)).symm

theorem periods_size (q : Law G) : size (periods q) ≤ H q := by
  rw [H_eq,← E_const q (size (periods q))]
  apply E_le
  intro y hy
  let w : periods q → G := fun u => u.val + y
  have hi : Function.Injective w := fun _ _ h => Subtype.ext (add_right_cancel h)
  have hp (u : periods q) : q.val (w u) = q.val y := u.property y
  have hh : (Nat.card (periods q):ℝ) * q.val y ≤ 1 := by
    calc
      _ = ∑ u : periods q, q.val (w u) := by
        simp only [hp,sum_const,nsmul_eq_mul,card_univ,Nat.card_eq_fintype_card]
      _ ≤ ∑ x, q.val x := by
        rw [← sum_image hi.injOn]
        exact sum_le_univ_sum_of_nonneg (nn q)
      _ = _ := total q
  have hx : 0 < (Nat.card (periods q):ℝ) := Nat.cast_pos.mpr Nat.card_pos
  have hl := log_nonpos (mul_nonneg hx.le hy.le) hh
  rw [log_mul hx.ne' hy.ne'] at hl
  unfold size
  linarith only [hl]

theorem plus_periods (ht : Binary G) (p q : Law G) (hq : R q q = 0)
    (x : G) {y : G} (hy : 0 < q.val y) :
    (plus p q).val (x+y) =
      (law p (project (periods q))).val (project (periods q) x) * q.val y := by
  rw [plus_atom ht]
  simp only [law,sum_mul]
  apply sum_congr rfl
  intro u _
  have he : u-x = u+x := by
    rw [sub_eq_add_neg,show -x = x from neg_eq_iff_add_eq_zero.mpr (ht x)]
  rw [project_eq,he,← add_assoc]
  split
  next h => rw [show q.val (u+x+y) = q.val y from h y]
  next h =>
    have h₀ : q.val (u+x+y) = 0 := by
      apply le_antisymm _ (nn _ _)
      by_contra! hu
      apply h
      intro z
      have hh := invariant ht hq hu hy z
      rwa [add_assoc (u+x) y (y+z),cancel2 ht] at hh
    rw [h₀,mul_zero,zero_mul]

theorem entropy_periods (ht : Binary G) (p q : Law G) (hq : R q q = 0) :
    H (plus p q) = info p (project (periods q)) + H q := by
  rw [H_eq,E_plus,info_E,← E_const p (H q),← E_add]
  apply E_eq
  intro x hx
  rw [H_eq,← E_const q (-log _),← E_add]
  apply E_eq
  intro y hy
  rw [plus_periods ht p q hq x hy,log_mul (law_pos _ _ hx).ne' hy.ne',neg_add]

theorem quotient_inverse (ht : Binary G) (p : Law G) :
    ∃ U : AddSubgroup G, size U + 2*info p (project U) ≤ H p + 257*R p p := by
  obtain ⟨q,hq,h⟩ := Spread.inverse ht p
  refine ⟨periods q,?_⟩
  have he := entropy_periods ht p q hq
  rw [R] at h
  linarith only [he,h,periods_size q]

end LogRank.Dyad
