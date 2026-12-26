module

public import RankCompetition.NR01.FluxSigned

/-!
A list of integer terms represents a polynomial in two variables of
weights two and one. Each term is homogenized to a common weight.
-/

@[expose] public section
set_option autoImplicit false
open RankCompetition.TR05.Radix
namespace RankCompetition.NR01.Flux.Packed

namespace Box

def signed : ℤ → Box → Box
  | .ofNat j, b => scalar j b
  | .negSucc j, b => (scalar (j+1) b).flip

theorem Represents.int {B m : ℕ} {x y a : ℝ} {b : Box}
    (ha : Represents B m x y b a) (i : ℤ) :
    Represents B m x y (signed i b) (i*a) := by
  cases i with
  | ofNat k => simpa [signed] using ha.times k
  | negSucc k =>
    rw [signed,show (↑(Int.negSucc k):ℝ)*a = -(((k+1:ℕ):ℝ)*a) by simp [Int.negSucc_eq];ring]
    exact (ha.times (k+1)).neg

end Box

structure Term where
  c : ℤ
  i : ℕ
  j : ℕ

abbrev Terms := List Term

def fit (n : ℕ) (p : Terms) := p.all (fun z => decide (2*z.i + z.j ≤ n))

noncomputable def evalP (X Y : ℝ) : Terms → ℝ
  | [] => 0
  | t::p => t.c * X^t.i * Y^t.j + evalP X Y p

def homogenize (n : ℕ) (X Y D : Box) : Terms → Box
  | [] => Box.nil
  | t::p =>
    let z := ((Box.signed t.c (X.power t.i)).mul (Y.power t.j)).mul
      (D.power (n-(2*t.i + t.j)))
    z.sum (homogenize n X Y D p)

theorem homogenizes {B m n : ℕ} {x y a b c : ℝ} {X Y D : Box}
    (ha : Box.Represents B m x y X (c^2*a)) (hb : Box.Represents B m x y Y (c*b))
    (hc : Box.Represents B m x y D c) {p : Terms} (hp : fit n p = true) :
    Box.Represents B m x y (homogenize n X Y D p) (c^n * evalP a b p) := by
  induction p with
  | nil => rw [evalP,mul_zero];exact Box.Represents.const_zero
  | cons t p ih =>
    simp only [fit,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at hp
    have h := (((ha.pow t.i).int t.c).prod (hb.pow t.j)).prod
      (hc.pow (n-(2*t.i+t.j)))
    rw [homogenize,evalP,mul_add]
    apply Box.Represents.add _ (ih hp.2)
    convert h using 1
    conv_lhs => rw [← Nat.add_sub_of_le hp.1,pow_add c,pow_add c,pow_mul c]
    rw [mul_pow,mul_pow]
    ring

end RankCompetition.NR01.Flux.Packed
