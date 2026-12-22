module

public import MatrixCertificates.Degree30Membership
public import MatrixCertificates.MultiplicationRank32Membership
public import MatrixCertificates.IntervalRoot

@[expose] public section

/-! Coefficient and interval interpretations of the actual product20 circuit.
The relation theorem uses exact, untruncated coefficient convolution. -/
namespace MultiplicationBudget.Cubic32
open Polynomial
open Degree30 (padd pscale pmul)

def chartList {R : Type*} [Zero R] [One R] [Add R] [Mul R] (p : Fin 35 → R) : List R :=
  let y : List R := [1]
  let x : List R := [0,1]
  let a := pmul x x
  let b := pmul (padd a (pscale (p 0) x)) (padd a (pscale (p 1) x))
  let c := pmul (padd (padd b (pscale (p 2) x)) (pscale (p 3) a)) (padd (padd b (pscale (p 4) x)) (pscale (p 5) a))
  let d := pmul (padd (padd b (pscale (p 6) x)) (pscale (p 7) a)) (padd (padd (padd c (pscale (p 8) x)) (pscale (p 9) a)) (pscale (p 10) b))
  let e := pmul (padd (padd (padd c (pscale (p 11) x)) (pscale (p 12) a)) (pscale (p 13) b)) (padd (padd (padd (padd d (pscale (p 14) x)) (pscale (p 15) a)) (pscale (p 16) b)) (pscale (p 17) c))
  let f := pmul (padd (padd (padd (padd d (pscale (p 18) x)) (pscale (p 19) a)) (pscale (p 20) b)) (pscale (p 21) c)) (padd (padd (padd (padd (padd e (pscale (p 22) x)) (pscale (p 23) a)) (pscale (p 24) b)) (pscale (p 25) c)) (pscale (p 26) d))
  (padd (padd (padd (padd (padd (padd (padd (pscale (p 27) y) (pscale (p 28) x)) (pscale (p 29) a)) (pscale (p 30) b)) (pscale (p 31) c)) (pscale (p 32) d)) (pscale (p 33) e)) (pscale (p 34) f))

def chart {R : Type*} [Zero R] [One R] [Add R] [Mul R] (p : Fin 35 → R) (i : Fin 33) : R :=
  (chartList p)[i.val]?.getD 0

section
set_option linter.unusedSectionVars false
variable {A B : Type*} [Zero A] [One A] [Add A] [Mul A] [Zero B] [One B] [Add B] [Mul B]
variable (P : A → B → Prop)

private theorem padd_rel
    (add : ∀ ⦃a b c d⦄, P a b → P c d → P (a+c) (b+d))
    {x x' y y'} (hx : List.Forall₂ P x x') (hy : List.Forall₂ P y y') :
    List.Forall₂ P (padd x y) (padd x' y') := by
  induction hx generalizing y y' with
  | nil => simpa [padd] using hy
  | cons h hs ih =>
    cases hy with
    | nil => exact .cons h hs
    | cons v vs => exact .cons (add h v) (ih vs)

private theorem pscale_rel (mul : ∀ ⦃a b c d⦄, P a b → P c d → P (a*c) (b*d))
    {x x' a b} (h : P a b) (hx : List.Forall₂ P x x') :
    List.Forall₂ P (pscale a x) (pscale b x') := by
  induction hx with
  | nil => exact .nil
  | cons hv _ ih => exact .cons (mul h hv) ih

private theorem pmul_rel (zero : P 0 0)
    (add : ∀ ⦃a b c d⦄, P a b → P c d → P (a+c) (b+d))
    (mul : ∀ ⦃a b c d⦄, P a b → P c d → P (a*c) (b*d))
    {x x' y y'} (hx : List.Forall₂ P x x') (hy : List.Forall₂ P y y') :
    List.Forall₂ P (pmul x y) (pmul x' y') := by
  induction hx with
  | nil => exact .nil
  | cons h _ ih => exact padd_rel P add (pscale_rel P mul h hy) (.cons zero ih)

private theorem getD_rel (zero : P 0 0) {a b} (h : List.Forall₂ P a b) (n : ℕ) :
    P (a[n]?.getD 0) (b[n]?.getD 0) := by
  induction h generalizing n with
  | nil => simpa using zero
  | cons h hs ih => cases n with
    | zero => simpa using h
    | succ n => simpa using ih n

theorem chart_rel (zero : P 0 0) (one : P 1 1)
    (add : ∀ ⦃a b c d⦄, P a b → P c d → P (a+c) (b+d))
    (mul : ∀ ⦃a b c d⦄, P a b → P c d → P (a*c) (b*d))
    (a : Fin 35 → A) (b : Fin 35 → B) (h : ∀ i, P (a i) (b i)) (i : Fin 33) :
    P (chart a i) (chart b i) := by
  apply getD_rel P zero
  have hy : List.Forall₂ P [1] [1] := .cons one .nil
  have hx : List.Forall₂ P [0,1] [0,1] := .cons zero hy
  have ha := pmul_rel P zero add mul hx hx
  have hb := pmul_rel P zero add mul (padd_rel P add ha (pscale_rel P mul (h 0) hx)) (padd_rel P add ha (pscale_rel P mul (h 1) hx))
  have hc := pmul_rel P zero add mul (padd_rel P add (padd_rel P add hb (pscale_rel P mul (h 2) hx)) (pscale_rel P mul (h 3) ha)) (padd_rel P add (padd_rel P add hb (pscale_rel P mul (h 4) hx)) (pscale_rel P mul (h 5) ha))
  have hd := pmul_rel P zero add mul (padd_rel P add (padd_rel P add hb (pscale_rel P mul (h 6) hx)) (pscale_rel P mul (h 7) ha)) (padd_rel P add (padd_rel P add (padd_rel P add hc (pscale_rel P mul (h 8) hx)) (pscale_rel P mul (h 9) ha)) (pscale_rel P mul (h 10) hb))
  have he := pmul_rel P zero add mul (padd_rel P add (padd_rel P add (padd_rel P add hc (pscale_rel P mul (h 11) hx)) (pscale_rel P mul (h 12) ha)) (pscale_rel P mul (h 13) hb)) (padd_rel P add (padd_rel P add (padd_rel P add (padd_rel P add hd (pscale_rel P mul (h 14) hx)) (pscale_rel P mul (h 15) ha)) (pscale_rel P mul (h 16) hb)) (pscale_rel P mul (h 17) hc))
  have hf := pmul_rel P zero add mul (padd_rel P add (padd_rel P add (padd_rel P add (padd_rel P add hd (pscale_rel P mul (h 18) hx)) (pscale_rel P mul (h 19) ha)) (pscale_rel P mul (h 20) hb)) (pscale_rel P mul (h 21) hc)) (padd_rel P add (padd_rel P add (padd_rel P add (padd_rel P add (padd_rel P add he (pscale_rel P mul (h 22) hx)) (pscale_rel P mul (h 23) ha)) (pscale_rel P mul (h 24) hb)) (pscale_rel P mul (h 25) hc)) (pscale_rel P mul (h 26) hd))
  exact (padd_rel P add (padd_rel P add (padd_rel P add (padd_rel P add (padd_rel P add (padd_rel P add (padd_rel P add (pscale_rel P mul (h 27) hy) (pscale_rel P mul (h 28) hx)) (pscale_rel P mul (h 29) ha)) (pscale_rel P mul (h 30) hb)) (pscale_rel P mul (h 31) hc)) (pscale_rel P mul (h 32) hd)) (pscale_rel P mul (h 33) he)) (pscale_rel P mul (h 34) hf))
end

theorem chart_actual (p : Fin 35 → ℝ) (i : Fin 33) :
    chart p i = (Rank32.wire .product20 (fun j=>C (p j)) X).coeff i.val := by
  have eq : Degree30.readPoly (chartList p) = Rank32.wire .product20 (fun j=>C (p j)) X := by
    simp only [chartList,Degree30.read_add,Degree30.read_scale,Degree30.read_mul,
      Degree30.readPoly,Rank32.wire,smul_eq_C_mul,C_0,C_1,mul_zero,mul_one,add_zero,zero_add]
  rw [←eq,Degree30.read_coeff]
  rfl

end MultiplicationBudget.Cubic32
