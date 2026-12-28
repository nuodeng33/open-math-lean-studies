module

public import LogRank.FastInvFields

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast

open Equiv Finset Matrix Jet Compression
open scoped Classical ComplexConjugate

variable {Z : Type} [Fintype Z] {d k l n : ℕ}

theorem commute_sum {V : Type} {L R : Module.End ℂ (V → V → ℂ)} (h : Commute L R)
    (F : V → V → ℂ) (n : ℕ) (f g : V) :
    ((L+R)^n) F f g = ∑ i ∈ range (n+1),
      (n.choose i:ℂ) * ((L^i) ((R^(n-i)) F) f g) := by
  rw [h.add_pow,LinearMap.sum_apply]
  simp only [Finset.sum_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [← nsmul_eq_mul',LinearMap.smul_apply,Pi.smul_apply,Pi.smul_apply,
    nsmul_eq_mul,mul_apply_eq_comp]

theorem poly_linear {I J : Type} [Fintype I] [Fintype J] (A : J → ℝ)
    (F : J → Tape I n → ℝ) (x : I → ℂ) :
    poly (fun y => ∑ j, A j * F j y) x = ∑ j, (A j:ℂ) * poly (F j) x := by
  simp only [poly,Complex.ofReal_sum,Complex.ofReal_mul,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

theorem poly_add {I : Type} [Fintype I] (U V : Tape I n → ℝ) (x : I → ℂ) :
    poly (fun y => U y + V y) x = poly U x + poly V x := by
  simp only [poly,Complex.ofReal_add,add_mul,sum_add_distrib]

variable (H : Op Z d) (x : Key Z d → ℂ)

theorem left_pow (G : Coef Z d → ℂ) (a : ℕ) (f g : Coef Z d) :
    (leftOp H x ^ a) (fun f g => (f (empty Z d):ℂ) * G g) f g =
      rd H x f a * G g := by
  induction a generalizing f with
  | zero => rw [pow_zero,rd_zero]; rfl
  | succ a ih =>
    rw [pow_succ',mul_apply_eq_comp,rd_next,sum_mul]
    unfold leftOp at *
    simp only [shift_apply,ih,id_eq,mul_assoc]

theorem right_pow (a : ℕ) (f g : Coef Z d) :
    (rightOp H x ^ a) baseF f g = (f (empty Z d):ℂ) * rd H x g a := by
  induction a generalizing g with
  | zero => rw [pow_zero,rd_zero]; rfl
  | succ a ih =>
    rw [pow_succ',mul_apply_eq_comp,rd_next,mul_sum]
    unfold rightOp at *
    simp only [shift_apply,ih,id_eq]
    exact sum_congr rfl fun _ _ => by ring

theorem solo_pow (n : ℕ) (f g : Coef Z d) :
    (soloOp H x ^ n) baseF f g =
    ∑ a ∈ range (n+1), (n.choose a:ℂ) * (rd H x f a * rd H x g (n-a)) := by
  rw [soloOp,commute_sum (left_right H x)]
  refine sum_congr rfl fun a _ => ?_
  have he : (rightOp H x ^ (n-a)) baseF =
      fun f g => (f (empty Z d):ℂ) * rd H x g (n-a) :=
    funext fun f => funext (right_pow H x _ f)
  rw [he]
  exact congrArg (_ * ·) (left_pow H x (fun g => rd H x g (n-a)) a f g)

def fullOp := bothOp H x + soloOp H x

theorem full_pow (hz : ∀ i, H (empty Z d) i = 0)
    {f g : Coef Z d} (hf : DegreeLE f k) (hg : DegreeLE g l) (hd : k+l ≤ d)
    (n : ℕ) : rd H x (concat f g) n = (fullOp H x ^ n) baseF f g := by
  induction n generalizing f g with
  | zero => rw [rd_zero,concat_nil,Complex.ofReal_mul,pow_zero]; rfl
  | succ n ih =>
    rw [rd,poly_cons,pow_succ',mul_apply_eq_comp]
    have hl (i : Key Z d) :
        poly (fun y => read H (concat f g) (n+1) (Match.cons i y)) x =
          (∑ a, (H a i:ℂ) * (fullOp H x ^ n) baseF (slice f a) g) +
          (∑ b, (H b i:ℂ) * (fullOp H x ^ n) baseF f (slice g b)) +
          ∑ a : Duo Z d, (shared H i a:ℂ) *
             (fullOp H x ^ n) baseF (slice f a.1) (slice g a.2) := by
      simp only [read_product_step H (hf.fits hg hd) i (hz i),poly_add,poly_linear]
      refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
      · exact sum_congr rfl fun a _ => congrArg (_ * ·) (ih (slice_degree hf a) hg)
      · exact sum_congr rfl fun b _ => congrArg (_ * ·) (ih hf (slice_degree hg b))
      · exact sum_congr rfl fun a _ => congrArg (_ * ·)
          (ih (slice_degree hf a.1) (slice_degree hg a.2))
    simp only [hl,mul_add,mul_sum,sum_add_distrib]
    rw [fullOp,LinearMap.add_apply,soloOp,LinearMap.add_apply]
    simp only [Pi.add_apply,bothOp,leftOp,rightOp,shift_apply,id_eq,linWeight,bothWeight,
      sum_mul,mul_assoc]
    conv_rhs => rw [add_comm]
    exact congrArg₂ (· + ·) (congrArg₂ (· + ·) sum_comm sum_comm) sum_comm

end LogRank.Square.Fast
