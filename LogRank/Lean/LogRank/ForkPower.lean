module

public import LogRank.ForkBasics

/-! Control convolution powers by one additive noise law. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Fork

open Finset Real
open scoped Classical
open LogRank.Spread
variable {A B C D I J G : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype I] [Fintype J] [Fintype G] [AddCommGroup G]
variable {u b t a e l m : ℝ} {n k : ℕ}

theorem loss_left (p q v : Law G) : Fork.loss p q ≤ Fork.loss (plus p v) q := by
  have ht := sum_drop v p q
  rw [plus_comm v p] at ht
  unfold Fork.loss
  linarith only [ht]

theorem loss_comm (p q : Law G) : Fork.loss p q = Fork.loss q p := by
  rw [Fork.loss,Fork.loss,plus_comm,add_comm]

theorem loss_right (p q v : Law G) : Fork.loss p q ≤ Fork.loss p (plus q v) := by
  rw [loss_comm,loss_comm p]
  exact loss_left _ _ _

theorem Source.d_up (X : Source G I) : X.d ≤ X.up.d := by
  simp only [d_eq,up,E_pair]
  refine E_le fun i _ => ?_
  rw [← E_const X.law (E X.law _)]
  apply E_le
  intro j _
  refine E_le fun k _ => ?_
  rw [← E_const X.law (Fork.loss _ _)]
  exact E_le fun _ _ => (loss_left _ _ _).trans (loss_right _ _ _)

def doubled (p : Law G) : ℕ → Law G
  | 0 => p
  | n+1 => plus (doubled p n) (doubled p n)

theorem doubled_shift (p : Law G) (n : ℕ) :
    doubled (plus p p) n = doubled p (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [doubled,ih]; rfl

theorem entropy_add (p q : Law G) : H (plus p q) ≤ H p + H q := by
  rw [← H_pair]
  exact info_mono (pair p q) (F := fun z => z.1 + z.2) (J := id)
    (by intro u v huv;rw [show u = v from huv]) |>.trans_eq (info_id _)

theorem entropy_nn (p : Law A) : 0 ≤ H p := by
  have h := H_pair p p
  have h' := info_mono (pair p p) (F := Prod.fst) (J := fun x => x)
    (by intro u v huv;rw [show u = v from huv])
  rw [info_id,h,info,show law (pair p p) Prod.fst = p from law_fst _ _] at h'
  linarith

theorem doubled_cost (p : Law G) (n : ℕ) :
    H (doubled p n) ≤ (2:ℝ)^n * H p := by
  induction n with
  | zero => simp [doubled]
  | succ n ih =>
    rw [doubled,pow_succ']
    exact (entropy_add _ _).trans (by linarith only [ih])

end LogRank.Fork
