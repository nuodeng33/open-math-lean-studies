module

public import LogRank.FastInvMove
public import LogRank.FastInvFactor

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Arc

open Equiv Finset Matrix Jet Compression
open scoped Classical ComplexConjugate

variable {Z : Type} [Fintype Z] {d h : ℕ}

theorem cuts_perm (Q : Op Z d) (f : Coef Z d) (x : Tape (Key Z d) h)
    (σ : Perm (Fin h)) : cuts Q f h (x ∘ σ) = cuts Q f h x := by
  have he (v : Coef Z d) : cuts Q f h (x ∘ σ) ⬝ᵥ v = cuts Q f h x ⬝ᵥ v := by
    rw [cuts_read,cuts_read]
    exact read_inv _ _ _ _ _
  funext i
  simpa [dotProduct,mul_ite] using he (fun j => if j = i then 1 else 0)

theorem cuts_take (P Q : Op Z d) (f : Coef Z d) (x : Tape (Key Z d) h) (i : Key Z d) :
    takeCol P i (cuts Q f h x) = cuts Q (takeCol P i f) h x := by
  have he (v : Coef Z d) :
      takeCol P i (cuts Q f h x) ⬝ᵥ v = cuts Q (takeCol P i f) h x ⬝ᵥ v := by
    rw [take_dot,cuts_dot,cuts_dot,take_dot,← mix_assoc,← mix_assoc,mix_comm _ (P.col i)]
  funext j
  simpa [dotProduct,mul_ite] using he (fun l => if l = j then 1 else 0)

theorem rd_head (P : Op Z d) (x : Key Z d → ℂ) (f : Coef Z d) (n : ℕ) :
    rd P x f (n+1) = ∑ i, x i * rd P x (takeCol P i f) n := by
  rw [rd,poly_cons]
  simp only [take_read,rd]

theorem rd_act (H P : Op Z d) (x : Key Z d → ℂ) (f : Coef Z d) (n : ℕ) :
    rd H (applyC P x) f n = rd (H*P) x f n := by
  rw [rd,rd,poly_matrix,read_reshape]

def splitRead (P Q : Op Z d) (x y : Key Z d → ℂ) (f : Coef Z d) (h s : ℕ) :=
  ∑ w, mono w y * rd P x (cuts Q f h w) s

theorem splitRead_first (P Q : Op Z d) (x y : Key Z d → ℂ) (f : Coef Z d) (h s : ℕ) :
    splitRead P Q x y f h (s+1) =
      ∑ i, x i * splitRead P Q x y (takeCol P i f) h s := by
  simp only [splitRead,rd_head,cuts_take,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem splitRead_second (P Q : Op Z d) (x y : Key Z d → ℂ) (f : Coef Z d) (h s : ℕ) :
    splitRead P Q x y f (h+1) s =
      ∑ i, y i * splitRead P Q x y (takeCol Q i f) h s := by
  rw [splitRead,csum_cons]
  simp only [splitRead,mono_cons,cuts_cons,mul_sum,mul_assoc]

theorem rd_split_head (H P Q : Op Z d) (x y z : Key Z d → ℂ) (a b : ℂ)
    (he : z = fun i => a * applyC P x i + b * applyC Q y i)
    (f : Coef Z d) (n : ℕ) :
    rd H z f (n+1) =
      a * (∑ i, x i * rd H z (takeCol (H*P) i f) n) +
      b * (∑ i, y i * rd H z (takeCol (H*Q) i f) n) := by
  have hs (R : Op Z d) (u : Key Z d → ℂ) :
      ∑ i, applyC R u i * rd H z (takeCol H i f) n =
        ∑ i, u i * rd H z (takeCol (H*R) i f) n := by
    have hc (i : Key Z d) (v : Coef Z d) :
        takeCol (H*R) i f ⬝ᵥ v = ∑ j, R j i * (takeCol H j f ⬝ᵥ v) := by
      simp only [dotProduct,takeCol,Matrix.mul_apply,sum_mul,mul_sum]
      conv_rhs => rw [sum_comm]
      refine sum_congr rfl fun _ _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    simp only [applyC,sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    simp only [rd,poly,read,hc,Complex.ofReal_sum,Complex.ofReal_mul,sum_mul,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [rd_head,← hs P,← hs Q]
  simp only [mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  have hj := congrFun he j
  rw [hj]
  ring

end LogRank.Square.Fast.Arc
