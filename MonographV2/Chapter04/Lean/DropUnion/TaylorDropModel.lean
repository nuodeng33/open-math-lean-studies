module

public import MatrixCertificates.Degree32CubicModel
public import DropUnion.GrassmannianCore

/-! DROP-FLAG §1:
Polymorphic shape-parameterized dyadic interval evaluator `chartShape` (with eager `FastJet`
Jacobian evaluation for fast kernel replay) and `7 × 7` low Taylor matrix Neumann-series
invertibility & uniform coefficient bounds across `Rank32.Shape` (`.square16`, `.product20`,
`.product24`). -/
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Polynomial MatrixCertificates.Dyadic
open scoped Matrix
open Degree30 (padd pscale pmul)
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000

/-! ### Part I: Eager `FastJet` for Single-Pass `33 × 33` Kernel Jacobian Verification -/

structure FastJet where
  val : I
  slopes : List I
  deriving Repr, DecidableEq, Inhabited

namespace FastJet

def zipAdd : List I → List I → List I
  | a :: as, b :: bs => (a + b) :: zipAdd as bs
  | a :: as, [] => a :: as
  | [], b :: bs => b :: bs
  | [], [] => []

def zipMul (av bv : I) : List I → List I → List I
  | sa :: as, sb :: bs => (sa * bv + av * sb) :: zipMul av bv as bs
  | _, _ => []

instance : Zero FastJet := ⟨⟨0, List.replicate 33 0⟩⟩
instance : One FastJet := ⟨⟨1, List.replicate 33 0⟩⟩
instance : Add FastJet := ⟨fun a b => ⟨a.val + b.val, zipAdd a.slopes b.slopes⟩⟩
instance : Mul FastJet := ⟨fun a b => ⟨a.val * b.val, zipMul a.val b.val a.slopes b.slopes⟩⟩

def Rel (a : FastJet) (b : Jet 33) : Prop :=
  a.val = b.val ∧ a.slopes = List.ofFn b.slope

private lemma zipAdd_ofFn : ∀ {n : ℕ} (f g : Fin n → I),
    zipAdd (List.ofFn f) (List.ofFn g) = List.ofFn (fun j => f j + g j)
  | 0, _, _ => rfl
  | _ + 1, f, g => by
    simp only [List.ofFn_succ, zipAdd]
    exact congrArg ((f 0 + g 0) :: ·) (zipAdd_ofFn (fun j => f j.succ) (fun j => g j.succ))

private lemma zipMul_ofFn (av bv : I) : ∀ {n : ℕ} (f g : Fin n → I),
    zipMul av bv (List.ofFn f) (List.ofFn g) = List.ofFn (fun j => f j * bv + av * g j)
  | 0, _, _ => rfl
  | _ + 1, f, g => by
    simp only [List.ofFn_succ, zipMul]
    exact congrArg ((f 0 * bv + av * g 0) :: ·)
      (zipMul_ofFn av bv (fun j => f j.succ) (fun j => g j.succ))

lemma rel_zero : Rel 0 0 := by
  refine ⟨rfl, ?_⟩
  change List.replicate 33 (0 : I) = List.ofFn (fun _ : Fin 33 => (0 : I))
  decide

lemma rel_one : Rel 1 1 := by
  refine ⟨rfl, ?_⟩
  change List.replicate 33 (0 : I) = List.ofFn (fun _ : Fin 33 => (0 : I))
  decide

lemma rel_add {a b : FastJet} {a' b' : Jet 33} (ha : Rel a a') (hb : Rel b b') :
    Rel (a + b) (a' + b') := by
  refine ⟨congrArg₂ (· + ·) ha.1 hb.1, ?_⟩
  change zipAdd a.slopes b.slopes = List.ofFn (fun j => a'.slope j + b'.slope j)
  rw [ha.2, hb.2, zipAdd_ofFn]

lemma rel_mul {a b : FastJet} {a' b' : Jet 33} (ha : Rel a a') (hb : Rel b b') :
    Rel (a * b) (a' * b') := by
  refine ⟨congrArg₂ (· * ·) ha.1 hb.1, ?_⟩
  change zipMul a.val b.val a.slopes b.slopes =
    List.ofFn (fun j => a'.slope j * b'.val + a'.val * b'.slope j)
  rw [ha.1, hb.1, ha.2, hb.2, zipMul_ofFn]

private lemma zero_add_I (x : I) : (0 : I) + x = x := by
  cases x
  change (⟨0 + _, 0 + _⟩ : I) = _
  simp

def fastInputJet (d : Cubic32.Box) (k : Fin 35) : FastJet :=
  let c : I := Cubic32.cp d k
  match d.slot k with
  | none => ⟨c, List.replicate 33 0⟩
  | some j => ⟨c + ⟨-d.radius, d.radius⟩, List.ofFn (fun i : Fin 33 => if i = j then 1 else 0)⟩

lemma rel_fastInputJet (d : Cubic32.Box) (k : Fin 35) :
    Rel (fastInputJet d k) (Cubic32.inputJet d k) := by
  unfold fastInputJet Cubic32.inputJet
  cases h : d.slot k with
  | none =>
    dsimp only []
    exact ⟨rfl, rel_zero.2⟩
  | some j =>
    dsimp only []
    refine ⟨rfl, ?_⟩
    change List.ofFn (fun i : Fin 33 => if i = j then (1 : I) else 0) =
      List.ofFn (fun i : Fin 33 => (0 : I) + (if i = j then 1 else 0))
    congr 1
    funext i
    exact (zero_add_I _).symm

end FastJet

/-! ### Part II: Polymorphic Shape Evaluator `chartListShape` & `basis7ListShape` -/

def basis8ListShape {R : Type*} [Zero R] [One R] [Add R] [Mul R]
    (s : Rank32.Shape) (p : Fin 35 → R) (idx : Fin 8) : List R :=
  let y : List R := [1]
  let x : List R := [0, 1]
  let a := pmul x x
  let b := pmul (padd a (pscale (p 0) x)) (padd a (pscale (p 1) x))
  let c := pmul (padd (padd b (pscale (p 2) x)) (pscale (p 3) a))
    (padd (padd b (pscale (p 4) x)) (pscale (p 5) a))
  let d := pmul (padd (padd b (pscale (p 6) x)) (pscale (p 7) a))
    (padd (padd (padd c (pscale (p 8) x)) (pscale (p 9) a)) (pscale (p 10) b))
  match idx.val with
  | 0 => y
  | 1 => x
  | 2 => a
  | 3 => b
  | 4 => c
  | 5 => d
  | 6 =>
    match s with
    | .square16 =>
      pmul (padd (padd b (pscale (p 11) x)) (pscale (p 12) a))
        (padd (padd (padd (padd d (pscale (p 13) x)) (pscale (p 14) a)) (pscale (p 15) b)) (pscale (p 16) c))
    | .product20 =>
      pmul (padd (padd (padd c (pscale (p 11) x)) (pscale (p 12) a)) (pscale (p 13) b))
        (padd (padd (padd (padd d (pscale (p 14) x)) (pscale (p 15) a)) (pscale (p 16) b)) (pscale (p 17) c))
    | .product24 =>
      pmul (padd (padd (padd (padd d (pscale (p 11) x)) (pscale (p 12) a))
          (pscale (p 13) b)) (pscale (p 14) c))
        (padd (padd (padd (padd d (pscale (p 15) x)) (pscale (p 16) a))
          (pscale (p 17) b)) (pscale (p 18) c))
  | _ =>
    match s with
    | .square16 =>
      let e := pmul (padd (padd b (pscale (p 11) x)) (pscale (p 12) a))
        (padd (padd (padd (padd d (pscale (p 13) x)) (pscale (p 14) a)) (pscale (p 15) b)) (pscale (p 16) c))
      pmul (padd (padd (padd (padd (padd e (pscale (p 17) x)) (pscale (p 18) a))
            (pscale (p 19) b)) (pscale (p 20) c)) (pscale (p 21) d))
          (padd (padd (padd (padd (padd e (pscale (p 22) x)) (pscale (p 23) a))
            (pscale (p 24) b)) (pscale (p 25) c)) (pscale (p 26) d))
    | .product20 =>
      let e := pmul (padd (padd (padd c (pscale (p 11) x)) (pscale (p 12) a)) (pscale (p 13) b))
        (padd (padd (padd (padd d (pscale (p 14) x)) (pscale (p 15) a)) (pscale (p 16) b)) (pscale (p 17) c))
      pmul (padd (padd (padd (padd d (pscale (p 18) x)) (pscale (p 19) a))
            (pscale (p 20) b)) (pscale (p 21) c))
          (padd (padd (padd (padd (padd e (pscale (p 22) x)) (pscale (p 23) a))
            (pscale (p 24) b)) (pscale (p 25) c)) (pscale (p 26) d))
    | .product24 =>
      let e := pmul (padd (padd (padd (padd d (pscale (p 11) x)) (pscale (p 12) a))
          (pscale (p 13) b)) (pscale (p 14) c))
        (padd (padd (padd (padd d (pscale (p 15) x)) (pscale (p 16) a))
          (pscale (p 17) b)) (pscale (p 18) c))
      pmul (padd (padd (padd c (pscale (p 19) x)) (pscale (p 20) a)) (pscale (p 21) b))
          (padd (padd (padd (padd (padd e (pscale (p 22) x)) (pscale (p 23) a))
            (pscale (p 24) b)) (pscale (p 25) c)) (pscale (p 26) d))

def chartListShape {R : Type*} [Zero R] [One R] [Add R] [Mul R]
    (s : Rank32.Shape) (p : Fin 35 → R) : List R :=
  let y : List R := [1]
  let x : List R := [0, 1]
  let a := pmul x x
  let b := pmul (padd a (pscale (p 0) x)) (padd a (pscale (p 1) x))
  let c := pmul (padd (padd b (pscale (p 2) x)) (pscale (p 3) a))
    (padd (padd b (pscale (p 4) x)) (pscale (p 5) a))
  let d := pmul (padd (padd b (pscale (p 6) x)) (pscale (p 7) a))
    (padd (padd (padd c (pscale (p 8) x)) (pscale (p 9) a)) (pscale (p 10) b))
  match s with
  | .square16 =>
    let e := pmul (padd (padd b (pscale (p 11) x)) (pscale (p 12) a))
      (padd (padd (padd (padd d (pscale (p 13) x)) (pscale (p 14) a)) (pscale (p 15) b)) (pscale (p 16) c))
    let f := pmul (padd (padd (padd (padd (padd e (pscale (p 17) x)) (pscale (p 18) a))
          (pscale (p 19) b)) (pscale (p 20) c)) (pscale (p 21) d))
        (padd (padd (padd (padd (padd e (pscale (p 22) x)) (pscale (p 23) a))
          (pscale (p 24) b)) (pscale (p 25) c)) (pscale (p 26) d))
    padd (padd (padd (padd (padd (padd (padd
      (pscale (p 27) y) (pscale (p 28) x)) (pscale (p 29) a))
      (pscale (p 30) b)) (pscale (p 31) c)) (pscale (p 32) d))
      (pscale (p 33) e)) (pscale (p 34) f)
  | .product20 =>
    let e := pmul (padd (padd (padd c (pscale (p 11) x)) (pscale (p 12) a)) (pscale (p 13) b))
      (padd (padd (padd (padd d (pscale (p 14) x)) (pscale (p 15) a)) (pscale (p 16) b)) (pscale (p 17) c))
    let f := pmul (padd (padd (padd (padd d (pscale (p 18) x)) (pscale (p 19) a))
          (pscale (p 20) b)) (pscale (p 21) c))
        (padd (padd (padd (padd (padd e (pscale (p 22) x)) (pscale (p 23) a))
          (pscale (p 24) b)) (pscale (p 25) c)) (pscale (p 26) d))
    padd (padd (padd (padd (padd (padd (padd
      (pscale (p 27) y) (pscale (p 28) x)) (pscale (p 29) a))
      (pscale (p 30) b)) (pscale (p 31) c)) (pscale (p 32) d))
      (pscale (p 33) e)) (pscale (p 34) f)
  | .product24 =>
    let e := pmul (padd (padd (padd (padd d (pscale (p 11) x)) (pscale (p 12) a))
        (pscale (p 13) b)) (pscale (p 14) c))
      (padd (padd (padd (padd d (pscale (p 15) x)) (pscale (p 16) a))
        (pscale (p 17) b)) (pscale (p 18) c))
    let f := pmul (padd (padd (padd c (pscale (p 19) x)) (pscale (p 20) a)) (pscale (p 21) b))
        (padd (padd (padd (padd (padd e (pscale (p 22) x)) (pscale (p 23) a))
          (pscale (p 24) b)) (pscale (p 25) c)) (pscale (p 26) d))
    padd (padd (padd (padd (padd (padd (padd
      (pscale (p 27) y) (pscale (p 28) x)) (pscale (p 29) a))
      (pscale (p 30) b)) (pscale (p 31) c)) (pscale (p 32) d))
      (pscale (p 33) e)) (pscale (p 34) f)

lemma chartListShape_eq_basis8 {R : Type*} [Zero R] [One R] [Add R] [Mul R]
    (s : Rank32.Shape) (p : Fin 35 → R) :
    chartListShape s p =
      let B := basis8ListShape s p
      padd (padd (padd (padd (padd (padd (padd
        (pscale (p 27) (B 0)) (pscale (p 28) (B 1))) (pscale (p 29) (B 2)))
        (pscale (p 30) (B 3))) (pscale (p 31) (B 4))) (pscale (p 32) (B 5)))
        (pscale (p 33) (B 6))) (pscale (p 34) (B 7)) := by
  cases s <;> rfl

def chartShape {R : Type*} [Zero R] [One R] [Add R] [Mul R]
    (s : Rank32.Shape) (p : Fin 35 → R) (i : Fin 33) : R :=
  (chartListShape s p)[i.val]?.getD 0

def basis7EntryShape {R : Type*} [Zero R] [One R] [Add R] [Mul R]
    (s : Rank32.Shape) (p : Fin 35 → R) (j : Fin 7) (k : ℕ) : R :=
  (basis8ListShape s p ⟨j.val, by omega⟩)[k]?.getD 0

section Rel
set_option linter.unusedSectionVars false
variable {A B : Type*} [Zero A] [One A] [Add A] [Mul A] [Zero B] [One B] [Add B] [Mul B]
variable (P : A → B → Prop)

private theorem padd_rel'
    (add : ∀ ⦃a b c d⦄, P a b → P c d → P (a + c) (b + d))
    {x x' y y'} (hx : List.Forall₂ P x x') (hy : List.Forall₂ P y y') :
    List.Forall₂ P (padd x y) (padd x' y') := by
  induction hx generalizing y y' with
  | nil => simpa [padd] using hy
  | cons h hs ih =>
    cases hy with
    | nil => exact .cons h hs
    | cons v vs => exact .cons (add h v) (ih vs)

private theorem pscale_rel' (mul : ∀ ⦃a b c d⦄, P a b → P c d → P (a * c) (b * d))
    {x x' a b} (h : P a b) (hx : List.Forall₂ P x x') :
    List.Forall₂ P (pscale a x) (pscale b x') := by
  induction hx with
  | nil => exact .nil
  | cons hv _ ih => exact .cons (mul h hv) ih

private theorem pmul_rel' (zero : P 0 0)
    (add : ∀ ⦃a b c d⦄, P a b → P c d → P (a + c) (b + d))
    (mul : ∀ ⦃a b c d⦄, P a b → P c d → P (a * c) (b * d))
    {x x' y y'} (hx : List.Forall₂ P x x') (hy : List.Forall₂ P y y') :
    List.Forall₂ P (pmul x y) (pmul x' y') := by
  induction hx with
  | nil => exact .nil
  | cons h _ ih => exact padd_rel' P add (pscale_rel' P mul h hy) (.cons zero ih)

private theorem getD_rel' (zero : P 0 0) {a b} (h : List.Forall₂ P a b) (n : ℕ) :
    P (a[n]?.getD 0) (b[n]?.getD 0) := by
  induction h generalizing n with
  | nil => simpa using zero
  | cons h _ ih => cases n with
    | zero => simpa using h
    | succ n => simpa using ih n

theorem basis8_rel (zero : P 0 0) (one : P 1 1)
    (add : ∀ ⦃a b c d⦄, P a b → P c d → P (a + c) (b + d))
    (mul : ∀ ⦃a b c d⦄, P a b → P c d → P (a * c) (b * d))
    (s : Rank32.Shape) (a : Fin 35 → A) (b : Fin 35 → B)
    (h : ∀ i, P (a i) (b i)) (idx : Fin 8) :
    List.Forall₂ P (basis8ListShape s a idx) (basis8ListShape s b idx) := by
  have hy : List.Forall₂ P [1] [1] := .cons one .nil
  have hx : List.Forall₂ P [0, 1] [0, 1] := .cons zero hy
  have ha := pmul_rel' P zero add mul hx hx
  have hb := pmul_rel' P zero add mul
    (padd_rel' P add ha (pscale_rel' P mul (h 0) hx))
    (padd_rel' P add ha (pscale_rel' P mul (h 1) hx))
  have hc := pmul_rel' P zero add mul
    (padd_rel' P add (padd_rel' P add hb (pscale_rel' P mul (h 2) hx)) (pscale_rel' P mul (h 3) ha))
    (padd_rel' P add (padd_rel' P add hb (pscale_rel' P mul (h 4) hx)) (pscale_rel' P mul (h 5) ha))
  have hd := pmul_rel' P zero add mul
    (padd_rel' P add (padd_rel' P add hb (pscale_rel' P mul (h 6) hx)) (pscale_rel' P mul (h 7) ha))
    (padd_rel' P add (padd_rel' P add (padd_rel' P add hc (pscale_rel' P mul (h 8) hx))
      (pscale_rel' P mul (h 9) ha)) (pscale_rel' P mul (h 10) hb))
  rcases idx with ⟨i, hi⟩
  interval_cases i
  · exact hy
  · exact hx
  · exact ha
  · exact hb
  · exact hc
  · exact hd
  · cases s with
    | square16 =>
      exact pmul_rel' P zero add mul
        (padd_rel' P add (padd_rel' P add hb (pscale_rel' P mul (h 11) hx)) (pscale_rel' P mul (h 12) ha))
        (padd_rel' P add (padd_rel' P add (padd_rel' P add (padd_rel' P add hd (pscale_rel' P mul (h 13) hx))
          (pscale_rel' P mul (h 14) ha)) (pscale_rel' P mul (h 15) hb)) (pscale_rel' P mul (h 16) hc))
    | product20 =>
      exact pmul_rel' P zero add mul
        (padd_rel' P add (padd_rel' P add (padd_rel' P add hc (pscale_rel' P mul (h 11) hx))
          (pscale_rel' P mul (h 12) ha)) (pscale_rel' P mul (h 13) hb))
        (padd_rel' P add (padd_rel' P add (padd_rel' P add (padd_rel' P add hd (pscale_rel' P mul (h 14) hx))
          (pscale_rel' P mul (h 15) ha)) (pscale_rel' P mul (h 16) hb)) (pscale_rel' P mul (h 17) hc))
    | product24 =>
      exact pmul_rel' P zero add mul
        (padd_rel' P add (padd_rel' P add (padd_rel' P add (padd_rel' P add hd (pscale_rel' P mul (h 11) hx))
          (pscale_rel' P mul (h 12) ha)) (pscale_rel' P mul (h 13) hb)) (pscale_rel' P mul (h 14) hc))
        (padd_rel' P add (padd_rel' P add (padd_rel' P add (padd_rel' P add hd (pscale_rel' P mul (h 15) hx))
          (pscale_rel' P mul (h 16) ha)) (pscale_rel' P mul (h 17) hb)) (pscale_rel' P mul (h 18) hc))
  · cases s with
    | square16 =>
      have he := pmul_rel' P zero add mul
        (padd_rel' P add (padd_rel' P add hb (pscale_rel' P mul (h 11) hx)) (pscale_rel' P mul (h 12) ha))
        (padd_rel' P add (padd_rel' P add (padd_rel' P add (padd_rel' P add hd (pscale_rel' P mul (h 13) hx))
          (pscale_rel' P mul (h 14) ha)) (pscale_rel' P mul (h 15) hb)) (pscale_rel' P mul (h 16) hc))
      exact pmul_rel' P zero add mul
        (padd_rel' P add (padd_rel' P add (padd_rel' P add (padd_rel' P add (padd_rel' P add he
          (pscale_rel' P mul (h 17) hx)) (pscale_rel' P mul (h 18) ha))
          (pscale_rel' P mul (h 19) hb)) (pscale_rel' P mul (h 20) hc)) (pscale_rel' P mul (h 21) hd))
        (padd_rel' P add (padd_rel' P add (padd_rel' P add (padd_rel' P add (padd_rel' P add he
          (pscale_rel' P mul (h 22) hx)) (pscale_rel' P mul (h 23) ha))
          (pscale_rel' P mul (h 24) hb)) (pscale_rel' P mul (h 25) hc)) (pscale_rel' P mul (h 26) hd))
    | product20 =>
      have he := pmul_rel' P zero add mul
        (padd_rel' P add (padd_rel' P add (padd_rel' P add hc (pscale_rel' P mul (h 11) hx))
          (pscale_rel' P mul (h 12) ha)) (pscale_rel' P mul (h 13) hb))
        (padd_rel' P add (padd_rel' P add (padd_rel' P add (padd_rel' P add hd (pscale_rel' P mul (h 14) hx))
          (pscale_rel' P mul (h 15) ha)) (pscale_rel' P mul (h 16) hb)) (pscale_rel' P mul (h 17) hc))
      exact pmul_rel' P zero add mul
        (padd_rel' P add (padd_rel' P add (padd_rel' P add (padd_rel' P add hd
          (pscale_rel' P mul (h 18) hx)) (pscale_rel' P mul (h 19) ha))
          (pscale_rel' P mul (h 20) hb)) (pscale_rel' P mul (h 21) hc))
        (padd_rel' P add (padd_rel' P add (padd_rel' P add (padd_rel' P add (padd_rel' P add he
          (pscale_rel' P mul (h 22) hx)) (pscale_rel' P mul (h 23) ha))
          (pscale_rel' P mul (h 24) hb)) (pscale_rel' P mul (h 25) hc)) (pscale_rel' P mul (h 26) hd))
    | product24 =>
      have he := pmul_rel' P zero add mul
        (padd_rel' P add (padd_rel' P add (padd_rel' P add (padd_rel' P add hd (pscale_rel' P mul (h 11) hx))
          (pscale_rel' P mul (h 12) ha)) (pscale_rel' P mul (h 13) hb)) (pscale_rel' P mul (h 14) hc))
        (padd_rel' P add (padd_rel' P add (padd_rel' P add (padd_rel' P add hd (pscale_rel' P mul (h 15) hx))
          (pscale_rel' P mul (h 16) ha)) (pscale_rel' P mul (h 17) hb)) (pscale_rel' P mul (h 18) hc))
      exact pmul_rel' P zero add mul
        (padd_rel' P add (padd_rel' P add (padd_rel' P add hc
          (pscale_rel' P mul (h 19) hx)) (pscale_rel' P mul (h 20) ha)) (pscale_rel' P mul (h 21) hb))
        (padd_rel' P add (padd_rel' P add (padd_rel' P add (padd_rel' P add (padd_rel' P add he
          (pscale_rel' P mul (h 22) hx)) (pscale_rel' P mul (h 23) ha))
          (pscale_rel' P mul (h 24) hb)) (pscale_rel' P mul (h 25) hc)) (pscale_rel' P mul (h 26) hd))

theorem chartShape_rel (zero : P 0 0) (one : P 1 1)
    (add : ∀ ⦃a b c d⦄, P a b → P c d → P (a + c) (b + d))
    (mul : ∀ ⦃a b c d⦄, P a b → P c d → P (a * c) (b * d))
    (s : Rank32.Shape) (a : Fin 35 → A) (b : Fin 35 → B)
    (h : ∀ i, P (a i) (b i)) (i : Fin 33) :
    P (chartShape s a i) (chartShape s b i) := by
  unfold chartShape
  rw [chartListShape_eq_basis8, chartListShape_eq_basis8]
  apply getD_rel' P zero
  have hb := basis8_rel P zero one add mul s a b h
  exact padd_rel' P add (padd_rel' P add (padd_rel' P add (padd_rel' P add
    (padd_rel' P add (padd_rel' P add (padd_rel' P add
      (pscale_rel' P mul (h 27) (hb 0)) (pscale_rel' P mul (h 28) (hb 1)))
      (pscale_rel' P mul (h 29) (hb 2))) (pscale_rel' P mul (h 30) (hb 3)))
      (pscale_rel' P mul (h 31) (hb 4))) (pscale_rel' P mul (h 32) (hb 5)))
      (pscale_rel' P mul (h 33) (hb 6))) (pscale_rel' P mul (h 34) (hb 7))

theorem basis7EntryShape_rel (zero : P 0 0) (one : P 1 1)
    (add : ∀ ⦃a b c d⦄, P a b → P c d → P (a + c) (b + d))
    (mul : ∀ ⦃a b c d⦄, P a b → P c d → P (a * c) (b * d))
    (s : Rank32.Shape) (a : Fin 35 → A) (b : Fin 35 → B)
    (h : ∀ i, P (a i) (b i)) (j : Fin 7) (k : ℕ) :
    P (basis7EntryShape s a j k) (basis7EntryShape s b j k) :=
  getD_rel' P zero (basis8_rel P zero one add mul s a b h ⟨j.val, by omega⟩) k

end Rel

theorem basis8_actual (s : Rank32.Shape) (p : Fin 35 → ℝ) (idx : Fin 8) :
    Degree30.readPoly (basis8ListShape s p idx) = wirePolyBasis35 s p idx := by
  rcases idx with ⟨i, hi⟩
  interval_cases i
  · change _ = wirePolyBasis35 s p 0
    cases s <;> simp [basis8ListShape, wirePolyBasis35, Degree30.readPoly]
  · change _ = wirePolyBasis35 s p 1
    cases s <;> simp [basis8ListShape, wirePolyBasis35, Degree30.readPoly]
  · change _ = wirePolyBasis35 s p 2
    cases s <;> simp [basis8ListShape, wirePolyBasis35, Degree30.read_mul, Degree30.readPoly]
  · change _ = wirePolyBasis35 s p 3
    cases s <;> simp [basis8ListShape, wirePolyBasis35, Degree30.read_add, Degree30.read_scale,
      Degree30.read_mul, Degree30.readPoly, Polynomial.smul_eq_C_mul]
  · change _ = wirePolyBasis35 s p 4
    cases s <;> simp [basis8ListShape, wirePolyBasis35, Degree30.read_add, Degree30.read_scale,
      Degree30.read_mul, Degree30.readPoly, Polynomial.smul_eq_C_mul]
  · change _ = wirePolyBasis35 s p 5
    cases s <;> simp [basis8ListShape, wirePolyBasis35, Degree30.read_add, Degree30.read_scale,
      Degree30.read_mul, Degree30.readPoly, Polynomial.smul_eq_C_mul]
  · change _ = wirePolyBasis35 s p 6
    cases s <;> simp [basis8ListShape, wirePolyBasis35, Degree30.read_add, Degree30.read_scale,
      Degree30.read_mul, Degree30.readPoly, Polynomial.smul_eq_C_mul]
  · change _ = wirePolyBasis35 s p 7
    cases s <;> simp [basis8ListShape, wirePolyBasis35, Degree30.read_add, Degree30.read_scale,
      Degree30.read_mul, Degree30.readPoly, Polynomial.smul_eq_C_mul]

theorem basis7EntryShape_actual (s : Rank32.Shape) (p : Fin 35 → ℝ) (j : Fin 7) (k : ℕ) :
    basis7EntryShape s p j k = (wirePolyBasis35 s p ⟨j.val, by omega⟩).coeff k := by
  rw [← basis8_actual s p ⟨j.val, by omega⟩, Degree30.read_coeff]
  rfl

theorem wire_eq_sum_wirePolyBasis35 (s : Rank32.Shape) (p : Fin 35 → ℝ) :
    Rank32.wire s (fun j => C (p j)) X =
      C (p 27) * wirePolyBasis35 s p 0 + C (p 28) * wirePolyBasis35 s p 1 +
      C (p 29) * wirePolyBasis35 s p 2 + C (p 30) * wirePolyBasis35 s p 3 +
      C (p 31) * wirePolyBasis35 s p 4 + C (p 32) * wirePolyBasis35 s p 5 +
      C (p 33) * wirePolyBasis35 s p 6 + C (p 34) * wirePolyBasis35 s p 7 := by
  have h0 : wirePolyBasis35 s p 0 = 1 := by cases s <;> rfl
  rw [h0, mul_one]
  cases s <;> rfl

theorem chartShape_actual (s : Rank32.Shape) (p : Fin 35 → ℝ) (i : Fin 33) :
    chartShape s p i = (Rank32.wire s (fun j => C (p j)) X).coeff i.val := by
  have eq : Degree30.readPoly (chartListShape s p) = Rank32.wire s (fun j => C (p j)) X := by
    rw [chartListShape_eq_basis8]
    rw [Degree30.read_add, Degree30.read_add, Degree30.read_add, Degree30.read_add,
      Degree30.read_add, Degree30.read_add, Degree30.read_add]
    simp only [Degree30.read_scale, basis8_actual, Polynomial.smul_eq_C_mul, wire_eq_sum_wirePolyBasis35]
  rw [← eq, Degree30.read_coeff]
  rfl

theorem wire_mem_span_wirePolyBasis35 (s : Rank32.Shape) (p : Fin 35 → ℝ) :
    Rank32.wire s (fun j => C (p j)) X ∈ Submodule.span ℝ (Set.range (wirePolyBasis35 s p)) := by
  rw [wire_eq_sum_wirePolyBasis35]
  have hb : ∀ idx : Fin 8, C (p ⟨27 + idx.val, by omega⟩) * wirePolyBasis35 s p idx ∈
      Submodule.span ℝ (Set.range (wirePolyBasis35 s p)) := by
    intro idx
    rw [← Polynomial.smul_eq_C_mul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨idx, rfl⟩)
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.add_mem _ (hb 0) (hb 1)) (hb 2)) (hb 3)) (hb 4)) (hb 5)) (hb 6)) (hb 7)

theorem system_cover_shape (s : Rank32.Shape) (d : Cubic32.Box) (i : Fin 33) :
    Covers (Cubic32.domain d) (chartShape s (Cubic32.inputJet d) i)
      (fun w => chartShape s (Cubic32.par d w) i) := by
  let params (k : Fin 35) : V 33 → ℝ := fun w => Cubic32.par d w k
  have h := chartShape_rel (Covers (Cubic32.domain d)) Covers.zero Covers.one
    (fun {_ _ _ _} hu hv => hu.add hv) (fun {_ _ _ _} hu hv => hu.mul hv)
    s (Cubic32.inputJet d) params (Cubic32.input_cover d) i
  have eq : chartShape s params i = (fun w => chartShape s (Cubic32.par d w) i) := by
    funext w
    exact chartShape_rel (fun (f : V 33 → ℝ) (a : ℝ) => f w = a) rfl rfl
      (fun {_ _ _ _} h1 h2 => congrArg₂ (· + ·) h1 h2)
      (fun {_ _ _ _} h1 h2 => congrArg₂ (· * ·) h1 h2)
      s params (Cubic32.par d w) (fun _ => rfl) i
  rwa [eq] at h

theorem system_center_shape (s : Rank32.Shape) (d : Cubic32.Box) (i : Fin 33) :
    (chartShape s (Cubic32.cp d) i).Mem (chartShape s (Cubic32.par d 0) i) := by
  apply chartShape_rel I.Mem I.mem_zero I.mem_one
    (fun {_ _ _ _} h1 h2 => h1.add h2) (fun {_ _ _ _} h1 h2 => h1.mul h2)
  intro k
  cases h : d.slot k <;> simpa [Cubic32.par, h, Cubic32.cp, Cubic32.scaled] using
    I.mem_point (d.center k)

theorem fastJet_slope_eq (s : Rank32.Shape) (d : Cubic32.Box) (ji : RI 33)
    (hfast : (chartListShape s (FastJet.fastInputJet d)).map FastJet.slopes =
      List.ofFn (fun i : Fin 33 => List.ofFn (fun j : Fin 33 => ji i j)))
    (i : Fin 33) :
    (chartShape s (Cubic32.inputJet d) i).slope = ji i := by
  have hrel : FastJet.Rel (chartShape s (FastJet.fastInputJet d) i)
      (chartShape s (Cubic32.inputJet d) i) :=
    chartShape_rel FastJet.Rel FastJet.rel_zero FastJet.rel_one
      (fun {_ _ _ _} => FastJet.rel_add) (fun {_ _ _ _} => FastJet.rel_mul)
      s (FastJet.fastInputJet d) (Cubic32.inputJet d) (FastJet.rel_fastInputJet d) i
  funext j
  have hi := congrArg (fun L : List (List I) => (L[i.val]?.getD [])[j.val]?.getD 0) hfast
  simp only [List.getElem?_map, List.getElem?_ofFn, i.isLt, j.isLt, ↓reduceDIte,
    Option.getD_some] at hi
  have hsl : ((chartShape s (FastJet.fastInputJet d) i).slopes)[j.val]?.getD 0 =
      (chartShape s (Cubic32.inputJet d) i).slope j := by
    rw [hrel.2, List.getElem?_ofFn]
    simp [j.isLt]
  rw [← hsl]
  unfold chartShape
  cases hx : (chartListShape s (FastJet.fastInputJet d))[i.val]? with
  | none =>
    have h0 : ((0 : FastJet).slopes)[j.val]?.getD 0 = 0 := by
      change (List.replicate 33 (0 : I))[j.val]?.getD 0 = 0
      rw [List.getElem?_replicate]
      simp [j.isLt]
    simpa [hx, h0] using hi
  | some fj =>
    simpa [hx] using hi

theorem center_eq_of_list (s : Rank32.Shape) (d : Cubic32.Box) (fc : Fin 33 → I)
    (hlist : chartListShape s (Cubic32.cp d) = List.ofFn fc) (i : Fin 33) :
    chartShape s (Cubic32.cp d) i = fc i := by
  unfold chartShape
  rw [hlist, List.getElem?_ofFn]
  simp [i.isLt]

/-- `w`-existence inside `Cubic32.domain d` for any polynomial `p` near `target` (`roots_of_raw`). -/
theorem exists_wire_param_in_box (s : Rank32.Shape) (d : Cubic32.Box)
    (target : Fin 33 → ℤ) (eta eb rb lb : ℤ)
    (rnum : Fin 33 → Fin 33 → ℤ) (fc : Fin 33 → I) (ji : RI 33)
    (hrad : 0 ≤ d.radius) (heta : 0 ≤ eta) (he : 0 ≤ eb) (hrb : 0 ≤ rb)
    (hl : 0 ≤ lb) (hL : lb < scale) (room : eb * scale + rb * eta + lb * d.radius ≤ d.radius * scale)
    (hcenter : ∀ i, chartShape s (Cubic32.cp d) i = fc i)
    (hjac : ∀ i, (chartShape s (Cubic32.inputJet d) i).slope = ji i)
    (boundJ : ∀ i, rowBound (errI (fun k j => I.point (rnum k j)) ji i) ≤ lb)
    (boundC : ∀ i, (dotI (fun j => I.point (rnum i j))
      (fun j => fc j + -(I.point (target j)))).bound ≤ eb)
    (boundR : ∀ i, rowBound (fun j => I.point (rnum i j)) ≤ rb)
    (p : ℝ[X]) (hd : p.natDegree ≤ 32)
    (near : ∀ i : Fin 33, |Cubic32.scaled (target i) - p.coeff i.val| ≤ Cubic32.scaled eta) :
    ∃ w ∈ Cubic32.domain d, Rank32.wire s (fun j => C (Cubic32.par d w j)) X = p := by
  let base (i : Fin 33) := Cubic32.scaled (target i)
  let R (i j : Fin 33) := Cubic32.scaled (rnum i j)
  have hh := roots_of_raw (fun w => chartShape s (Cubic32.par d w)) base
    (fun i => (chartShape s (Cubic32.inputJet d) i).val)
    (fun j => fc j + -(I.point (target j))) (fun k j => I.point (rnum k j)) ji R
    d.radius eta eb rb lb hrad heta he hrb hl hL room (fun _ _ => I.mem_point _)
  have hdom : {x : V 33 | ‖x‖ ≤ Cubic32.scaled d.radius} = Cubic32.domain d := by
    ext x
    change ‖x‖ ≤ Cubic32.scaled d.radius ↔ ∀ j, |x j| ≤ Cubic32.scaled d.radius
    have hn : 0 ≤ Cubic32.scaled d.radius := div_nonneg (by exact_mod_cast hrad) I.scale_pos.le
    simpa only [Real.norm_eq_abs] using (pi_norm_le_iff_of_nonneg (x := x) hn)
  have hf (i : Fin 33) : Covers {x : V 33 | ‖x‖ ≤ Cubic32.scaled d.radius}
      (⟨(chartShape s (Cubic32.inputJet d) i).val, ji i⟩ : Jet 33)
      (fun x => chartShape s (Cubic32.par d x) i) := by
    rw [← hjac]
    have pack (z : Jet 33) : (⟨z.val, z.slope⟩ : Jet 33) = z := rfl
    rw [hdom, pack]
    exact system_cover_shape s d i
  have hc (i : Fin 33) :
      (fc i + -(I.point (target i))).Mem (chartShape s (Cubic32.par d 0) i - base i) := by
    rw [← hcenter]
    exact (system_center_shape s d i).add (I.mem_point _).neg
  obtain ⟨w, hw_norm, hw⟩ := hh hf hc boundJ boundC boundR (fun i => p.coeff i.val) near
  have hw_dom : w ∈ Cubic32.domain d := by rwa [← hdom]
  refine ⟨w, hw_dom, ?_⟩
  ext i
  by_cases lt : i < 33
  · exact (chartShape_actual s (Cubic32.par d w) ⟨i, lt⟩).symm.trans (congrFun hw ⟨i, lt⟩)
  · have hh_deg := Rank32.wire_degree s (Cubic32.par d w)
    rw [coeff_eq_zero_of_natDegree_lt (hh_deg.trans_lt (by omega)),
      coeff_eq_zero_of_natDegree_lt (hd.trans_lt (by omega))]

/-! ### Part III: `7 × 7` Low Taylor Matrix Neumann Inversion & Uniform Coefficient Bound -/

def J7Box (s : Rank32.Shape) (d : Cubic32.Box) : RI 7 :=
  fun i j => basis7EntryShape s (fun r => (Cubic32.inputJet d r).val) j i.val

/-- Uniform `7 × 7` low Taylor identity-echelon basis `U : Fin 7 → ℝ[X]` over `Cubic32.domain d`
certified by a `7 × 7` integer preconditioner `r7num`. -/
theorem low_taylor7_basis_on_box (s : Rank32.Shape) (d : Cubic32.Box)
    (r7num : Fin 7 → Fin 7 → ℤ) (lb7 rb7 b7max : ℤ)
    (hlb7 : 0 ≤ lb7) (hL7 : lb7 < scale) (hrb7 : 0 ≤ rb7) (hb7 : 0 ≤ b7max)
    (herr7 : ∀ i : Fin 7, rowBound (errI (fun k j => I.point (r7num k j)) (J7Box s d) i) ≤ lb7)
    (hrow7 : ∀ i : Fin 7, rowBound (fun j => I.point (r7num i j)) ≤ rb7)
    (hcoeff7 : ∀ j : Fin 7, ∀ k : Fin 33,
      (basis7EntryShape s (fun r => (Cubic32.inputJet d r).val) j k.val).bound ≤ b7max)
    {w : V 33} (hw : w ∈ Cubic32.domain d) :
    let p := Cubic32.par d w
    let M : ℝ := 7 * ((rb7 : ℝ) / ((scale - lb7 : ℤ) : ℝ)) * ((b7max : ℝ) / (scale : ℝ))
    0 ≤ M ∧
    ∃ U : Fin 7 → ℝ[X],
      (∀ m : Fin 7, U m ∈ Submodule.span ℝ (Set.range (wirePolyBasis35 s p))) ∧
      (∀ m : Fin 7, HasCap 32 (U m)) ∧
      (∀ m i : Fin 7, (U m).coeff i.val = if i = m then 1 else 0) ∧
      (∀ m : Fin 7, ∀ k : Fin 33, |(U m).coeff k.val| ≤ M) := by
  intro p M
  have hsc_pos : (0 : ℝ) < (scale : ℝ) := I.scale_pos
  have hgap_pos : (0 : ℝ) < ((scale - lb7 : ℤ) : ℝ) := by exact_mod_cast sub_pos.mpr hL7
  have hC_nn : 0 ≤ (rb7 : ℝ) / ((scale - lb7 : ℤ) : ℝ) :=
    div_nonneg (by exact_mod_cast hrb7) hgap_pos.le
  have hB_nn : 0 ≤ (b7max : ℝ) / (scale : ℝ) :=
    div_nonneg (by exact_mod_cast hb7) hsc_pos.le
  have hM_nn : 0 ≤ M := mul_nonneg (mul_nonneg (by norm_num) hC_nn) hB_nn
  refine ⟨hM_nn, ?_⟩
  let pI : Fin 35 → I := fun r => (Cubic32.inputJet d r).val
  have hp_mem : ∀ r : Fin 35, (pI r).Mem (p r) :=
    fun r => (Cubic32.input_cover d r).value w hw
  have hbasis_mem : ∀ (j : Fin 7) (k : ℕ),
      (basis7EntryShape s pI j k).Mem ((wirePolyBasis35 s p ⟨j.val, by omega⟩).coeff k) := by
    intro j k
    rw [← basis7EntryShape_actual s p j k]
    exact basis7EntryShape_rel I.Mem I.mem_zero I.mem_one
      (fun {_ _ _ _} h1 h2 => h1.add h2) (fun {_ _ _ _} h1 h2 => h1.mul h2)
      s pI p hp_mem j k
  let S : RM 7 := fun i j => (wirePolyBasis35 s p ⟨j.val, by omega⟩).coeff i.val
  let R : RM 7 := fun i j => Cubic32.scaled (r7num i j)
  let r7I : RI 7 := fun i j => I.point (r7num i j)
  have hr7 : ∀ i j : Fin 7, (r7I i j).Mem (R i j) := fun _ _ => I.mem_point _
  have hs7 : ∀ i j : Fin 7, (J7Box s d i j).Mem (S i j) := fun i j => hbasis_mem j i.val
  let K : ℝ := (lb7 : ℝ) / (scale : ℝ)
  have hK0 : 0 ≤ K := div_nonneg (by exact_mod_cast hlb7) hsc_pos.le
  have hK1 : K < 1 := (div_lt_one hsc_pos).mpr (by exact_mod_cast hL7)
  have hrowsK : ∀ i : Fin 7, (rowBound (errI r7I (J7Box s d) i) : ℝ) / (scale : ℝ) ≤ K :=
    fun i => div_le_div_of_nonneg_right (by exact_mod_cast herr7 i) hsc_pos.le
  -- Fundamental Neumann contraction estimate on `V 7`: `(1 - K) * ‖v‖ ≤ ‖lin R (lin S v)‖`
  have hneumann : ∀ v : V 7, (1 - K) * ‖v‖ ≤ ‖lin R (lin S v)‖ := by
    intro v
    have heqI : lin (1 - R * S) v = v - lin R (lin S v) := by
      change (1 - R * S) *ᵥ v = v - R *ᵥ (S *ᵥ v)
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec]
    have hcorr : ‖v - lin R (lin S v)‖ ≤ K * ‖v‖ := by
      rw [← heqI]
      refine (pi_norm_le_iff_of_nonneg (mul_nonneg hK0 (norm_nonneg v))).mpr fun i => ?_
      rw [Real.norm_eq_abs]
      have hc := (correction_bound hr7 hs7 v 0 i).trans
        (mul_le_mul_of_nonneg_right (hrowsK i) dist_nonneg)
      simpa only [sub_zero, dist_zero_right] using hc
    have htri : ‖v‖ ≤ ‖v - lin R (lin S v)‖ + ‖lin R (lin S v)‖ := by
      simpa using norm_add_le (v - lin R (lin S v)) (lin R (lin S v))
    linarith only [htri, hcorr]
  have hinjS : Function.Injective (lin S) := by
    intro u v huv
    have h0 : lin S (u - v) = 0 := by rw [map_sub, huv, sub_self]
    have hn := hneumann (u - v)
    rw [h0, map_zero, norm_zero] at hn
    have hnorm0 : ‖u - v‖ ≤ 0 := nonpos_of_mul_nonpos_right hn (sub_pos.mpr hK1)
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hnorm0)
  have hsurjS : Function.Surjective (lin S) :=
    LinearMap.injective_iff_surjective.mp hinjS
  have hex_c : ∀ m : Fin 7, ∃ c : V 7,
      lin S c = (fun i : Fin 7 => if i = m then (1 : ℝ) else 0) ∧
      ∀ j : Fin 7, |c j| ≤ (rb7 : ℝ) / ((scale - lb7 : ℤ) : ℝ) := by
    intro m
    let em : V 7 := fun i => if i = m then 1 else 0
    obtain ⟨c, hc⟩ := hsurjS em
    refine ⟨c, hc, fun j => ?_⟩
    have hem_le : ∀ k : Fin 7, |em k| ≤ 1 := by
      intro k; dsimp [em]; split_ifs <;> norm_num
    have hR_em : ‖lin R (lin S c)‖ ≤ (rb7 : ℝ) / (scale : ℝ) := by
      rw [hc]
      refine (pi_norm_le_iff_of_nonneg (div_nonneg (by exact_mod_cast hrb7) hsc_pos.le)).mpr fun i => ?_
      rw [Real.norm_eq_abs, lin_apply]
      have hd := dot_abs_bound (hr7 i) hem_le zero_le_one
      rw [mul_one] at hd
      exact hd.trans (div_le_div_of_nonneg_right (by exact_mod_cast hrow7 i) hsc_pos.le)
    have hn := (hneumann c).trans hR_em
    have h1K : 1 - K = ((scale - lb7 : ℤ) : ℝ) / (scale : ℝ) := by
      dsimp [K]; push_cast; rw [sub_div, div_self hsc_pos.ne']
    rw [h1K] at hn
    have hmul := mul_le_mul_of_nonneg_right hn hsc_pos.le
    have hsimp1 : (((scale - lb7 : ℤ) : ℝ) / (scale : ℝ) * ‖c‖) * (scale : ℝ) =
        ((scale - lb7 : ℤ) : ℝ) * ‖c‖ := by
      rw [mul_right_comm, div_mul_cancel₀ _ hsc_pos.ne']
    have hsimp2 : ((rb7 : ℝ) / (scale : ℝ)) * (scale : ℝ) = (rb7 : ℝ) :=
      div_mul_cancel₀ _ hsc_pos.ne'
    rw [hsimp1, hsimp2] at hmul
    have hcnorm : ‖c‖ ≤ (rb7 : ℝ) / ((scale - lb7 : ℤ) : ℝ) :=
      (le_div_iff₀' hgap_pos).mpr hmul
    exact (Real.norm_eq_abs (c j) ▸ norm_le_pi_norm c j).trans hcnorm
  choose c hc_eq hc_bd using hex_c
  refine ⟨fun m => ∑ j : Fin 7, c m j • wirePolyBasis35 s p ⟨j.val, by omega⟩,
    fun m => ?_, fun m => ?_, fun m i => ?_, fun m k => ?_⟩
  · exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j.val, by omega⟩, rfl⟩)
  · obtain ⟨_, hle32, htri⟩ := wirePolyBasis35_triangular s p
    intro r hr
    rw [coeff_sum_finset]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [poly_coeff_smul,
      (htri ⟨j.val, by omega⟩).1 r (lt_of_le_of_lt (hle32 _) hr), mul_zero]
  · rw [coeff_sum_finset]
    have hlin := congrFun (hc_eq m) i
    rw [lin_apply] at hlin
    unfold dotR at hlin
    rw [← hlin]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [poly_coeff_smul, mul_comm]
  · rw [coeff_sum_finset]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ j : Fin 7,
        |(c m j • wirePolyBasis35 s p ⟨j.val, by omega⟩).coeff k.val| ≤
          ((rb7 : ℝ) / ((scale - lb7 : ℤ) : ℝ)) * ((b7max : ℝ) / (scale : ℝ)) := by
      intro j
      rw [poly_coeff_smul, abs_mul]
      have hbk : |(wirePolyBasis35 s p ⟨j.val, by omega⟩).coeff k.val| ≤
          (b7max : ℝ) / (scale : ℝ) :=
        (hbasis_mem j k.val).abs_le.trans
          (div_le_div_of_nonneg_right (by exact_mod_cast hcoeff7 j k) hsc_pos.le)
      exact mul_le_mul (hc_bd m j) hbk (abs_nonneg _) hC_nn
    calc ∑ j : Fin 7, |(c m j • wirePolyBasis35 s p ⟨j.val, by omega⟩).coeff k.val|
        ≤ ∑ _j : Fin 7, ((rb7 : ℝ) / ((scale - lb7 : ℤ) : ℝ)) * ((b7max : ℝ) / (scale : ℝ)) :=
          Finset.sum_le_sum fun j _ => hterm j
      _ = M := by simp [M, mul_assoc]


/-! ### Part IV: Direct List-Zipped `33 × 33` Preconditioner Checker (Zero `getElem?` Lookups) -/

def dotListI : List I → List I → I
  | a :: as, b :: bs => a * b + dotListI as bs
  | _, _ => 0

lemma dotListI_ofFn : ∀ {n : ℕ} (a b : Fin n → I),
    dotListI (List.ofFn a) (List.ofFn b) = dotI a b
  | 0, _, _ => rfl
  | _ + 1, a, b => by
    unfold dotI
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.foldr_cons]
    exact congrArg ((a 0 * b 0) + ·) (dotListI_ofFn (fun j => a j.succ) (fun j => b j.succ))

def sumBoundListI : List I → ℤ
  | a :: as => a.bound + sumBoundListI as
  | [] => 0

lemma sumBoundListI_ofFn : ∀ {n : ℕ} (a : Fin n → I),
    sumBoundListI (List.ofFn a) = rowBound a
  | 0, _ => rfl
  | _ + 1, a => by
    unfold rowBound
    rw [List.ofFn_succ, List.ofFn_succ, List.sum_cons, sumBoundListI]
    exact congrArg ((a 0).bound + ·) (sumBoundListI_ofFn (fun j => a j.succ))

def rowErrSumList (i : ℕ) (rRow : List I) : ℕ → List (List I) → ℤ
  | _, [] => 0
  | j, jCol :: rest =>
      ((if i = j then (1 : I) else 0) + -(dotListI rRow jCol)).bound + rowErrSumList i rRow (j + 1) rest

private lemma rowErrSumList_go (i : Fin 33) (rRow : Fin 33 → I) (ji : RI 33) :
    ∀ (m : ℕ) (hm : m ≤ 33),
      rowErrSumList i.val (List.ofFn rRow) (33 - m)
        ((List.finRange m).map (fun t : Fin m => List.ofFn (fun k : Fin 33 => ji k ⟨33 - m + t.val, by omega⟩))) =
      ((List.finRange m).map (fun t : Fin m => (errI (fun _ b => rRow b) ji i ⟨33 - m + t.val, by omega⟩).bound)).sum
  | 0, _ => rfl
  | m + 1, hm => by
    rw [List.finRange_succ, List.map_cons, List.map_cons, List.sum_cons, rowErrSumList]
    simp only [Fin.val_zero, add_zero, List.map_map]
    have hhead : ((if i.val = 33 - (m + 1) then (1 : I) else 0) +
        -(dotListI (List.ofFn rRow) (List.ofFn (fun k : Fin 33 => ji k ⟨33 - (m + 1), by omega⟩)))).bound =
        (errI (fun _ b => rRow b) ji i ⟨33 - (m + 1), by omega⟩).bound := by
      rw [dotListI_ofFn]
      unfold errI
      have hiff : (i.val = 33 - (m + 1)) ↔ (i = ⟨33 - (m + 1), by omega⟩) :=
        ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
      exact congrArg I.bound (congrArg (· + _) (if_congr hiff rfl rfl))
    have h1 : 33 - (m + 1) + 1 = 33 - m := by omega
    have htail := rowErrSumList_go i rRow ji m (by omega)
    have hmap1 : ((List.finRange m).map (Function.comp
        (fun t : Fin (m + 1) => List.ofFn (fun k : Fin 33 => ji k ⟨33 - (m + 1) + t.val, by omega⟩)) Fin.succ)) =
        (List.finRange m).map (fun t : Fin m => List.ofFn (fun k : Fin 33 => ji k ⟨33 - m + t.val, by omega⟩)) := by
      refine List.map_congr_left fun t _ => ?_
      dsimp [Function.comp]
      congr 1; funext k; congr 1; ext; dsimp; omega
    have hmap2 : ((List.finRange m).map (Function.comp
        (fun t : Fin (m + 1) => (errI (fun _ b => rRow b) ji i ⟨33 - (m + 1) + t.val, by omega⟩).bound) Fin.succ)) =
        (List.finRange m).map (fun t : Fin m => (errI (fun _ b => rRow b) ji i ⟨33 - m + t.val, by omega⟩).bound) := by
      refine List.map_congr_left fun t _ => ?_
      dsimp [Function.comp]
      congr 2; ext; dsimp; omega
    rw [hhead, h1, hmap1, hmap2, htail]

theorem rowBound_errI_eq_list (rnum : Fin 33 → Fin 33 → ℤ) (ji : RI 33) (i : Fin 33) :
    rowBound (errI (fun k j => I.point (rnum k j)) ji i) =
      rowErrSumList i.val (List.ofFn (fun j : Fin 33 => I.point (rnum i j))) 0
        (List.ofFn (fun j : Fin 33 => List.ofFn (fun k : Fin 33 => ji k j))) := by
  have h := rowErrSumList_go i (fun j => I.point (rnum i j)) ji 33 (le_refl 33)
  have hcols : ((List.finRange 33).map (fun t : Fin 33 =>
      List.ofFn (fun k : Fin 33 => ji k ⟨33 - 33 + t.val, by omega⟩))) =
      List.ofFn (fun j : Fin 33 => List.ofFn (fun k : Fin 33 => ji k j)) := by
    rw [List.ofFn_eq_map]
    refine List.map_congr_left fun t _ => ?_
    congr 1; funext k; congr 1; ext; dsimp; omega
  have hrhs : ((List.finRange 33).map (fun t : Fin 33 =>
      (errI (fun _ b => I.point (rnum i b)) ji i ⟨33 - 33 + t.val, by omega⟩).bound)).sum =
      rowBound (errI (fun k j => I.point (rnum k j)) ji i) := by
    unfold rowBound
    rw [List.ofFn_eq_map]
    congr 1
  rw [hcols, hrhs] at h
  exact h.symm

end MultiplicationBudget.DropUnion
