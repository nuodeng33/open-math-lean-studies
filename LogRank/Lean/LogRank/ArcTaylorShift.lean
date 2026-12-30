module

public import LogRank.ArcSpace
public import LogRank.FastInvIdentity

/-! Column contractions commute, so their weighted shifts have an exact binomial formula. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Arc.Taylor

open Finset Matrix Jet Compression
open scoped Classical
variable {Z : Type} [Fintype Z] {d : ℕ}

theorem take_comm (H U : Op Z d) (i j : Key Z d) (f : Coef Z d) :
    takeCol H j (takeCol U i f) = takeCol U i (takeCol H j f) := by
  have he (x : Coef Z d) :
      takeCol H j (takeCol U i f) ⬝ᵥ x = takeCol U i (takeCol H j f) ⬝ᵥ x := by
    simp only [take_dot]
    rw [← mix_assoc,mix_comm (U.col i),mix_assoc]
  funext a
  simpa [dotProduct,mul_ite] using he (fun b => if b = a then 1 else 0)

def delta (H : Op Z d) (x : Key Z d → ℂ) := shift x (takeCol H) (fun _ => id)

def initial (f _g : Coef Z d) := (f (empty Z d) : ℂ)

theorem delta_comm (H U : Op Z d) (x : Key Z d → ℂ) :
    Commute (delta U x) (delta H x) :=
  shift_comm (take_comm H U) (fun _ _ _ => rfl)

theorem delta_power (U : Op Z d) (x : Key Z d → ℂ) (n : ℕ)
    (F : PairF Z d) (f g : Coef Z d) :
    (delta U x ^ n) F f g = ∑ y : Tape (Key Z d) n, mono y x * F (cuts U f n y) g := by
  induction n generalizing f with
  | zero => simp [mono,cuts]
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp,csum_cons]
    unfold delta at *
    simp only [shift_apply,id_eq,ih,mono_cons,cuts_cons,mul_sum,mul_assoc]

theorem rd_cut (H : Op Z d) (x : Key Z d → ℂ) (f : Coef Z d) (n : ℕ) :
    rd H x f (n+1) = ∑ i, x i * rd H x (takeCol H i f) n := by
  rw [rd,poly_cons]
  simp only [rd,take_read]

theorem delta_rd (H : Op Z d) (x : Key Z d → ℂ) (n : ℕ) (f g : Coef Z d) :
    (delta H x ^ n) initial f g = rd H x f n := by
  induction n generalizing f with
  | zero => rw [pow_zero,rd_zero]; rfl
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp,rd_cut]
    unfold delta at *
    simp only [shift_apply,id_eq,ih]

theorem delta_add (H U : Op Z d) (x : Key Z d → ℂ) (n : ℕ) (f g : Coef Z d) :
    ((delta U x + delta H x) ^ n) initial f g = rd (H+U) x f n := by
  induction n generalizing f with
  | zero => rw [pow_zero,rd_zero]; rfl
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp,LinearMap.add_apply,Pi.add_apply,Pi.add_apply,rd_cut]
    have he (i : Key Z d) :
        takeCol (H+U) i f = takeCol H i f + takeCol U i f := by
      funext a
      simp only [takeCol,Matrix.add_apply,Pi.add_apply,add_mul,sum_add_distrib]
    unfold delta at *
    simp only [shift_apply,id_eq,ih,he,rd,poly,read,add_dotProduct,Complex.ofReal_add,
      add_mul,sum_add_distrib,mul_add]
    exact add_comm _ _

theorem rd_add (H U : Op Z d) (x : Key Z d → ℂ) (n : ℕ) (f : Coef Z d) :
    rd (H+U) x f n =
      ∑ i ∈ range (n+1), (n.choose i : ℂ) *
        ∑ y : Tape (Key Z d) i, mono y x * rd H x (cuts U f i y) (n-i) := by
  rw [← delta_add H U x n f f,commute_sum (delta_comm H U x)]
  refine sum_congr rfl fun i _ => ?_
  rw [delta_power]
  simp only [delta_rd]

end LogRank.Square.Fast.Arc.Taylor
