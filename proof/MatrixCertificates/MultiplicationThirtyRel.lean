module

public import MatrixCertificates.MultiplicationThirty

@[expose] public section

namespace MultiplicationBudget.Degree30

section
variable {A B : Type*} [Zero A] [One A] [Add A] [Mul A] [Zero B] [One B] [Add B] [Mul B]
variable (P : A → B → Prop)

omit [Zero A] [One A] [Mul A] [Zero B] [One B] [Mul B] in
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

omit [Zero A] [One A] [Add A] [Zero B] [One B] [Add B] in
private theorem pscale_rel (mul : ∀ ⦃a b c d⦄, P a b → P c d → P (a*c) (b*d))
    {x x' a b} (h : P a b) (hx : List.Forall₂ P x x') :
    List.Forall₂ P (pscale a x) (pscale b x') := by
  induction hx with
  | nil => exact .nil
  | cons hv _ ih => exact .cons (mul h hv) ih

omit [One A] [One B] in
private theorem pmul_rel (zero : P 0 0)
    (add : ∀ ⦃a b c d⦄, P a b → P c d → P (a+c) (b+d))
    (mul : ∀ ⦃a b c d⦄, P a b → P c d → P (a*c) (b*d))
    {x x' y y'} (hx : List.Forall₂ P x x') (hy : List.Forall₂ P y y') :
    List.Forall₂ P (pmul x y) (pmul x' y') := by
  induction hx with
  | nil => exact .nil
  | cons h _ ih => exact padd_rel P add (pscale_rel P mul h hy) (.cons zero ih)

omit [One A] [Add A] [Mul A] [One B] [Add B] [Mul B] in
private theorem getD_rel (zero : P 0 0) {a b} (h : List.Forall₂ P a b) (n : ℕ) :
    P (a[n]?.getD 0) (b[n]?.getD 0) := by
  induction h generalizing n with
  | nil => simpa using zero
  | cons h hs ih => cases n with
    | zero => simpa using h
    | succ n => simpa using ih n

/-- Parametricity for the complete six-product chart. It also works for
interval-valued interpretations, which need not form a ring. -/
theorem chart_rel (zero : P 0 0) (one : P 1 1)
    (add : ∀ ⦃a b c d⦄, P a b → P c d → P (a+c) (b+d))
    (mul : ∀ ⦃a b c d⦄, P a b → P c d → P (a*c) (b*d))
    (a : Fin 35 → A) (b : Fin 35 → B) (h : ∀ i, P (a i) (b i)) (i : Fin 31) :
    P (chart a i) (chart b i) := by
  apply getD_rel P zero
  have h0 : List.Forall₂ P [1] [1] := .cons one .nil
  have h1 : List.Forall₂ P [0,1] [0,1] := .cons zero h0
  have h2 := pmul_rel P zero add mul h1 h1
  have h4 := pmul_rel P zero add mul (padd_rel P add h2 (pscale_rel P mul (h 0) h1)) (padd_rel P add h2 (pscale_rel P mul (h 1) h1))
  have h8 := pmul_rel P zero add mul (padd_rel P add (padd_rel P add h4 (pscale_rel P mul (h 2) h1)) (pscale_rel P mul (h 3) h2)) (padd_rel P add (padd_rel P add h4 (pscale_rel P mul (h 4) h1)) (pscale_rel P mul (h 5) h2))
  have h10 := pmul_rel P zero add mul (padd_rel P add h2 (pscale_rel P mul (h 6) h1)) (padd_rel P add (padd_rel P add (padd_rel P add h8 (pscale_rel P mul (h 7) h1)) (pscale_rel P mul (h 8) h2)) (pscale_rel P mul (h 9) h4))
  have h20 := pmul_rel P zero add mul (padd_rel P add (padd_rel P add (padd_rel P add (padd_rel P add h10 (pscale_rel P mul (h 10) h1)) (pscale_rel P mul (h 11) h2)) (pscale_rel P mul (h 12) h4)) (pscale_rel P mul (h 13) h8)) (padd_rel P add (padd_rel P add (padd_rel P add (padd_rel P add h10 (pscale_rel P mul (h 14) h1)) (pscale_rel P mul (h 15) h2)) (pscale_rel P mul (h 16) h4)) (pscale_rel P mul (h 17) h8))
  have h30 := pmul_rel P zero add mul (padd_rel P add (padd_rel P add (padd_rel P add (padd_rel P add h10 (pscale_rel P mul (h 18) h1)) (pscale_rel P mul (h 19) h2)) (pscale_rel P mul (h 20) h4)) (pscale_rel P mul (h 21) h8)) (padd_rel P add (padd_rel P add (padd_rel P add (padd_rel P add (padd_rel P add h20 (pscale_rel P mul (h 22) h1)) (pscale_rel P mul (h 23) h2)) (pscale_rel P mul (h 24) h4)) (pscale_rel P mul (h 25) h8)) (pscale_rel P mul (h 26) h10))
  exact (padd_rel P add (padd_rel P add (padd_rel P add (padd_rel P add (padd_rel P add (padd_rel P add (padd_rel P add (pscale_rel P mul (h 27) h0) (pscale_rel P mul (h 28) h1)) (pscale_rel P mul (h 29) h2)) (pscale_rel P mul (h 30) h4)) (pscale_rel P mul (h 31) h8)) (pscale_rel P mul (h 32) h10)) (pscale_rel P mul (h 33) h20)) (pscale_rel P mul (h 34) h30))

end
end MultiplicationBudget.Degree30
