module

public import LogRank.ArcReadSlot
public import LogRank.ArcFour

/-! Rectangular families of marked slots. At each Gaussian sample their cost
can be calculated using two real coefficient vectors. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Arc.Swap

open Equiv Finset Real Matrix Jet Compression
open scoped Classical ComplexConjugate

variable {Z U V : Type} [Fintype Z] [Fintype U] [Fintype V] {d k h n m s : ℕ}
    {H G J : Op Z d} {f : Coef Z d} {r t u a b C X : ℝ}

abbrev Rect (Z : Type) (d : ℕ) (U : Type) := Matrix (Key Z d) U ℝ
abbrev Pair (U V : Type) (n m : ℕ) := Tape U n × Tape V m

variable {M : Rect Z d U} {Q : Rect Z d V}

def paired (M : Rect Z d U) (Q : Rect Z d V) (f : Coef Z d) (n m : ℕ)
    (p : Pair U V n m) : Coef Z d :=
  cuts Q (cuts M f n p.1) m p.2

omit [Fintype U] [Fintype V] in
def tail (M : Rect Z d U) (Q : Rect Z d V) (x : Tape U n) (y : Tape V m) : Coef Z d :=
  mix (mixChain fun i => M.col (x i)) (mixChain fun i => Q.col (y i))

omit [Fintype U] in
theorem dot_cuts (M : Rect Z d U) (f v : Coef Z d) (x : Tape U n) :
    cuts M f n x ⬝ᵥ v = f ⬝ᵥ mix (mixChain (fun i => M.col (x i))) v := by
  induction n generalizing f with
  | zero => rw [cuts,mixChain,one_mix]
  | succ n ih =>
    rw [cuts,ih,take_dot,chain_step,mix_assoc]
    rfl

omit [Fintype U] [Fintype V] in
theorem with_tail (M : Rect Z d U) (Q : Rect Z d V) (f v : Coef Z d) (p : Pair U V n m) :
    paired M Q f n m p ⬝ᵥ v =
      (fun a => slice f a ⬝ᵥ v) ⬝ᵥ tail M Q p.1 p.2 := by
  rw [paired,dot_cuts,dot_cuts,← mix_assoc,← tail,mix,adjoint,transpose_transpose,
    dotProduct,dotProduct,Fintype.sum_prod_type]
  simp only [slice,dotProduct,Moment.tens,sum_mul]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  ring

omit [Fintype U] in
private theorem after_cuts (hM : ∀ i, M (empty Z d) i = 0)
    (hf : ∀ a : Key Z d, k < a.val.length + n → f a = 0)
    (x : Tape U m) (a : Key Z d) (h : k < a.val.length+n+m) :
    cuts M f m x a = 0 := by
  induction m generalizing f n with
  | zero => exact hf _ h
  | succ m ih =>
    rw [cuts]
    apply ih (n := n+1) _ _ (by omega)
    intro b hb
    refine sum_eq_zero fun c _ => ?_
    by_cases he : c = empty Z d
    · exact mul_eq_zero_of_left (he ▸ hM _) _
    have hp : 0 < c.val.length := List.length_pos_iff.mpr fun e => he (Subtype.ext e)
    apply mul_eq_zero_of_right
    refine sum_eq_zero fun w _ => ?_
    by_cases hw : c.val.length + b.val.length = w.val.length
    · exact mul_eq_zero_of_right _ (hf w (by omega))
    exact mul_eq_zero_of_left (cut_length _ _ _ hw) _

omit [Fintype U] [Fintype V] in
theorem paired_drop (hM : ∀ i, M (empty Z d) i = 0) (hQ : ∀ i, Q (empty Z d) i = 0)
    (hf : DegreeLE f k) (p : Pair U V n m) (a : Key Z d)
    (h : k < a.val.length+n+m) : paired M Q f n m p a = 0 := by
  exact after_cuts hQ (n := n) (fun b hb =>
    after_cuts hM (n := 0) (k := k) (fun c hc => hf c hc) p.1 b hb) p.2 a h

def array (r : ℝ) (H : Op Z d) (M : Rect Z d U) (Q : Rect Z d V)
    (f : Coef Z d) (s n m : ℕ) (p : Pair U V n m) (g : Option (Key Z d) → ℂ) :=
  poly (liftT r H (paired M Q f n m p) s) g

def scan (r : ℝ) (H : Op Z d) (f : Coef Z d) (s : ℕ)
    (g : Option (Key Z d) → ℂ) (a : Key Z d) :=
  poly (liftT r H (slice f a) s) g

omit [Fintype U] [Fintype V] in
theorem array_scan (r : ℝ) (H : Op Z d) (M : Rect Z d U) (Q : Rect Z d V)
    (f : Coef Z d) (s : ℕ) (p : Pair U V n m) (g : Option (Key Z d) → ℂ) :
    array r H M Q f s n m p g =
      ∑ a, (tail M Q p.1 p.2 a : ℂ) * scan r H f s g a := by
  have hu (x : Tape (Option (Key Z d)) s) :
      read (extCol H) (paired M Q f n m p) s x =
        ∑ a, read (extCol H) (slice f a) s x * tail M Q p.1 p.2 a :=
    with_tail _ _ _ _ _
  unfold array scan
  simp only [poly,liftT,hu,Complex.ofReal_sum,Complex.ofReal_mul,mul_sum,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

def tally (M : Rect Z d U) (Q : Rect Z d V) (f : Coef Z d) (n m : ℕ) : ℝ :=
  ∑ x : Tape U n, ∑ y : Tape V m, (f ⬝ᵥ tail M Q x y)^2

theorem array_ce (r : ℝ) (H : Op Z d) (M : Rect Z d U) (Q : Rect Z d V)
    (f : Coef Z d) (s n m : ℕ) (g : Option (Key Z d) → ℂ) :
    ce (fun p => array r H M Q f s n m p g) =
      tally M Q (fun a => (scan r H f s g a).re) n m +
      tally M Q (fun a => (scan r H f s g a).im) n m := by
  rw [ce_sum,en_sum,en_sum,Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [tally,dotProduct,array_scan,Complex.re_sum,Complex.im_sum,Complex.mul_re,
    Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero,
    mul_comm (tail _ _ _ _ _)]

end LogRank.Square.Fast.Arc.Swap
