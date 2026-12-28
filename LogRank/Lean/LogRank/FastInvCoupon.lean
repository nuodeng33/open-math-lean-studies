module

public import LogRank.FastInvIdentity
public import LogRank.FastInvStack

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast

open Equiv Finset Matrix Jet Compression
open scoped Classical ComplexConjugate

variable {I Z : Type} [Fintype I] [Fintype Z] {d k h : ℕ}

theorem applyC_stack_cons (T : Matrix I (I × I) ℝ) (X : PairTape I (h+1) (h+1) → ℂ)
    (i : I) (x : Tape I h) :
    applyC (stack T (h+1)) X (Match.cons i x) =
      ∑ a, (T i a:ℂ) * applyC (stack T h) (fun p => X (packS I h h (a,p))) x := by
  rw [applyC,← Equiv.sum_comp (packS I h h)
    (fun q => (stack T (h+1) (Match.cons i x) q:ℂ) * X q),Fintype.sum_prod_type]
  simp only [applyC,mul_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun p _ => ?_
  rw [stack,link_entry,Match.cons_zero,Match.tail_cons,Complex.ofReal_mul,mul_assoc]

variable (r : ℝ) (G H : Op Z d)

theorem both_expand (x : Key Z d → ℂ) (F : PairF Z d) (f g : Coef Z d) (h : ℕ) :
    (bothOp H x ^ h) F f g =
      ∑ y, mono y x * applyC (stack (shared H) h)
        (fun p => F (cuts 1 f h p.1) (cuts 1 g h p.2)) y := by
  induction h generalizing f g with
  | zero =>
    rw [pow_zero]
    simp [mono,applyC,stack,cuts]
  | succ h ih =>
    rw [pow_succ',mul_apply_eq_comp,csum_cons]
    change shift (bothWeight H x) _ _ ((bothOp H x ^ h) F) f g = _
    rw [shift_apply]
    simp only [bothWeight,sum_mul]
    simp only [ih,mono_cons,applyC_stack_cons,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun y _ => sum_congr rfl fun a _ => ?_
    have hu (p : PairTape (Key Z d) h h) :
        F (cuts 1 f (h+1) (packS _ h h (a,p)).1)
          (cuts 1 g (h+1) (packS _ h h (a,p)).2) =
        F (cuts 1 (slice f a.1) h p.1) (cuts 1 (slice g a.2) h p.2) := by
      change F (cuts 1 f _ (Match.cons _ _)) (cuts 1 g _ (Match.cons _ _)) = _
      rw [cuts_cons,cuts_cons,take_one,take_one]
    simp only [hu]
    ring

def jets (f : Coef Z d) (s h : ℕ) (x : Tape (Key Z d) h) (g : Option (Key Z d) → ℂ) :=
  poly (liftT r H (cuts G f h x) s) g

def doubled (f : Coef Z d) (s h : ℕ) (p : PairTape (Key Z d) h h)
    (g : Option (Key Z d) → ℂ) :=
  ct (fun i => jets r G H f s h i g) (fun i => jets r G H f s h i g) p

def joined (T : Bi Z d) (f : Coef Z d) (s h : ℕ) (x : Tape (Key Z d) h)
    (g : Option (Key Z d) → ℂ) :=
  applyC (stack T h) (fun p => doubled r G H f s h p g) x

def coupon (f : Coef Z d) (k h : ℕ) (g : Option (Key Z d) → ℂ) :=
  (mixedCoef r k h:ℂ) * coat (joined r G H (shared H) f (k-h) h) g

def output (f : Coef Z d) (k : ℕ) (g : Option (Key Z d) → ℂ) :=
  (leadCoef k:ℂ) * poly (liftT r H (concat f f) (k+k)) g

theorem coupon_base (f : Coef Z d) (k : ℕ) :
    coupon r 1 H f k 0 = fun g => poly (liftT r H f k) g * poly (liftT r H f k) g := by
  have he : mixedCoef r k 0 = 1 := by
    have hp : (k.factorial:ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    simp [mixedCoef,hp]
  funext g
  simp [coupon,he,coat,cover,joined,applyC,stack,doubled,ct,jets,cuts,mono]

theorem coupon_sum (hz : ∀ i, H (empty Z d) i = 0)
    {f : Coef Z d} (hf : DegreeLE f k) (hd : k+k ≤ d) (g : Option (Key Z d) → ℂ) :
    output r H f k g = ∑ h ∈ range (k+1), coupon r 1 H f k h g := by
  rw [output,lift_identity r H g hz hf hd]
  refine sum_congr rfl fun h _ => ?_
  rw [both_expand]
  rfl

end LogRank.Square.Fast
