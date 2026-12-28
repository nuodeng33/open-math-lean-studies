module

public import LogRank.FastInvLift

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast

open Equiv Finset Matrix Jet Compression
open scoped Classical ComplexConjugate

variable {Z : Type} [Fintype Z] {d : ℕ}

abbrev Coef (Z : Type) (d : ℕ) := Key Z d → ℝ
abbrev PairF (Z : Type) (d : ℕ) := Coef Z d → Coef Z d → ℂ

theorem take_one (a : Key Z d) (f : Coef Z d) :
    takeCol 1 a f = slice f a := by
  funext b
  simp [takeCol,Matrix.one_apply,ite_mul]

theorem slice_comm (f : Coef Z d) (a b : Key Z d) :
    slice (slice f a) b = slice (slice f b) a := by
  have he (x : Coef Z d) :
      slice (slice f a) b ⬝ᵥ x = slice (slice f b) a ⬝ᵥ x := by
    simp only [← take_one,take_dot]
    rw [← mix_assoc,mix_comm (Matrix.col _ a),mix_assoc]
  funext i
  simpa [dotProduct,mul_ite] using he (fun j => if j = i then 1 else 0)

def shift {V A : Type} [Fintype A] (w : A → ℂ) (L R : A → V → V) :
    Module.End ℂ (V → V → ℂ) where
  toFun F f g := ∑ i, w i * F (L i f) (R i g)
  map_add' := by
    intro F G
    funext f g
    simp only [Pi.add_apply,mul_add,sum_add_distrib]
  map_smul' := by
    intro c F
    funext f g
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
    exact sum_congr rfl fun _ _ => by ring

theorem shift_apply {V A : Type} [Fintype A] (w : A → ℂ) (L R : A → V → V)
    (F : V → V → ℂ) (f g : V) :
    shift w L R F f g = ∑ i, w i * F (L i f) (R i g) := rfl

theorem shift_comm {V A B : Type} [Fintype A] [Fintype B]
    {w : A → ℂ} {v : B → ℂ} {L R : A → V → V} {U T : B → V → V}
    (hl : ∀ i j x, U j (L i x) = L i (U j x))
    (hr : ∀ i j x, T j (R i x) = R i (T j x)) :
    Commute (shift w L R) (shift v U T) := by
  apply LinearMap.ext
  intro F
  funext f g
  simp only [mul_apply_eq_comp,shift_apply,mul_sum,hl,hr]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

variable (H : Op Z d) (x : Key Z d → ℂ)

def linWeight (a : Key Z d) := ∑ i, x i * (H a i : ℂ)

def bothWeight (a : Duo Z d) := ∑ i, x i * (shared H i a : ℂ)

def leftOp := shift (linWeight H x) (fun a f => slice f a) (fun _ => id)
def rightOp := shift (linWeight H x) (fun _ => id) (fun a f => slice f a)
def bothOp := shift (bothWeight H x) (fun a f => slice f a.1) (fun a f => slice f a.2)
def soloOp := leftOp H x + rightOp H x

theorem left_right : Commute (leftOp H x) (rightOp H x) :=
  shift_comm (fun _ _ _ => rfl) (fun _ _ _ => rfl)

theorem both_solo : Commute (bothOp H x) (soloOp H x) :=
  Commute.add_right
    (show Commute (bothOp H x) (leftOp H x) from
      shift_comm (fun _ _ _ => slice_comm _ _ _) (fun _ _ _ => rfl))
    (show Commute (bothOp H x) (rightOp H x) from
      shift_comm (fun _ _ _ => rfl) (fun _ _ _ => slice_comm _ _ _))

def baseF (f g : Coef Z d) : ℂ := (f (empty Z d):ℂ) * g (empty Z d)
def rd (f : Coef Z d) (n : ℕ) := poly (read H f n) x

theorem rd_zero (f : Coef Z d) : rd H x f 0 = f (empty Z d) := by
  simp [rd,poly,read_nil,mono]

theorem rd_next (f : Coef Z d) (n : ℕ) :
    rd H x f (n+1) = ∑ a, linWeight H x a * rd H x (slice f a) n := by
  rw [rd,poly_cons]
  trans ∑ i, ∑ a, x i * (H a i:ℂ) * rd H x (slice f a) n
  · refine sum_congr rfl fun i _ => ?_
    simp only [rd,poly,read_step,Complex.ofReal_sum,Complex.ofReal_mul,sum_mul,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [sum_comm]
  simp only [linWeight,sum_mul]

end LogRank.Square.Fast
