module

public import Ch6Upper.Eight55Data
public import Ch6Upper.PolyBallBridge
public import Spectra.Extension

/-!
# Real 8-Gate Polynomial Model and `B224` Soundness for `EIGHT-55` (`eight55.py`, pp. 121–123)

Defines:
1. The exact 8-gate real monic polynomial map `eight55Poly : VecN 55 → ℝ[X]` and proves:
   - `eight55Poly_natDegree_le`: `(eight55Poly z).natDegree ≤ 55`,
   - `eight55Poly_coeff_55`: `(eight55Poly z).coeff 55 = 1`,
   - `eight55Poly_computes`: `Computes (inputs ℝ) 8 (eight55Poly z)` via the equal-head pair
     `U₁ = (M + L + F + G)(M + L - F - G) = P + 2D` and `U₂ = (M - L + F - G)(M - L - F + G) = P - 2D`,
   - `eight55Map_analyticAt`: `AnalyticAt ℝ eight55Map z` for all `z : VecN 55`.
2. The computable `B224` forward evaluator `evalEight55Ball` and Jacobian column evaluator
   `evalEight55JacCol` with complete `PolyMem` and `PolyDiffAt` soundness.
-/

@[expose] public section

namespace Ch6Upper.Eight55

open Polynomial MultiplicationBudget
open Ch6Upper.Dyadic224

/-! ### 1. Generic List Linear Combinations (`rLin`, `bLin`, `dbLin`) -/

noncomputable def rLinAux (acc : ℝ[X]) : List ℝ → List ℝ[X] → ℝ[X]
  | c :: cs, b :: bs => rLinAux (acc + C c * b) cs bs
  | _, _ => acc

noncomputable def rLin (cs : List ℝ) (bs : List ℝ[X]) : ℝ[X] := rLinAux 0 cs bs

def bLinAux (acc : List B224) : List B224 → List (List B224) → List B224
  | c :: cs, b :: bs => bLinAux (pAdd acc (pScale c b)) cs bs
  | _, _ => acc

def bLin (cs : List B224) (bs : List (List B224)) : List B224 := bLinAux [] cs bs

def dbLinAux (acc : List B224) :
    List B224 → List B224 → List (List B224) → List (List B224) → List B224
  | c :: cs, dc :: dcs, b :: bs, db :: dbs =>
      dbLinAux (pAdd acc (pAdd (pScale dc b) (pScale c db))) cs dcs bs dbs
  | _, _, _, _ => acc

def dbLin (cs dcs : List B224) (bs dbs : List (List B224)) : List B224 :=
  dbLinAux [] cs dcs bs dbs

noncomputable def drLinAux (acc : ℝ[X]) :
    List ℝ → List ℝ → List ℝ[X] → List ℝ[X] → ℝ[X]
  | c :: cs, dc :: dcs, b :: bs, db :: dbs =>
      drLinAux (acc + (C dc * b + C c * db)) cs dcs bs dbs
  | _, _, _, _ => acc

noncomputable def drLin (cs dcs : List ℝ) (bs dbs : List ℝ[X]) : ℝ[X] :=
  drLinAux 0 cs dcs bs dbs

noncomputable def rSubCoeff (P B : ℝ[X]) (deg : ℕ) : ℝ[X] :=
  P - C (P.coeff deg) * B

def bSubCoeff (P B : List B224) (deg : ℕ) : List B224 :=
  pSub P (pScale (pGet P deg) B)

lemma polyMem_bSubCoeff {P B : ℝ[X]} {pb bb : List B224} (deg : ℕ)
    (hP : PolyMem P pb) (hB : PolyMem B bb) :
    PolyMem (rSubCoeff P B deg) (bSubCoeff pb bb deg) :=
  polyMem_sub hP (polyMem_scale (hP deg) hB)

lemma polyMem_bLinAux : ∀ (acc : ℝ[X]) (accb : List B224)
    (cs : List ℝ) (csb : List B224) (bs : List ℝ[X]) (bsb : List (List B224)),
    PolyMem acc accb →
    List.Forall₂ (fun c cb => cb.Mem c) cs csb →
    List.Forall₂ PolyMem bs bsb →
    PolyMem (rLinAux acc cs bs) (bLinAux accb csb bsb)
  | _acc, _accb, [], [], _, _, hacc, _, _ => hacc
  | _acc, _accb, _ :: _, _ :: _, [], [], hacc, _, _ => hacc
  | acc, accb, c :: cs, cb :: csb, b :: bs, bb :: bsb, hacc,
      List.Forall₂.cons hc hcs, List.Forall₂.cons hb hbs =>
    polyMem_bLinAux (acc + C c * b) (pAdd accb (pScale cb bb)) cs csb bs bsb
      (polyMem_add hacc (polyMem_scale hc hb)) hcs hbs

lemma polyMem_bLin {cs : List ℝ} {csb : List B224} {bs : List ℝ[X]} {bsb : List (List B224)}
    (hcs : List.Forall₂ (fun c cb => cb.Mem c) cs csb)
    (hbs : List.Forall₂ PolyMem bs bsb) :
    PolyMem (rLin cs bs) (bLin csb bsb) :=
  polyMem_bLinAux 0 [] cs csb bs bsb polyMem_zero hcs hbs

lemma polyMem_dbLinAux : ∀ (acc : ℝ[X]) (accb : List B224)
    (cs dcs : List ℝ) (csb dcsb : List B224)
    (bs dbs : List ℝ[X]) (bsb dbsb : List (List B224)),
    PolyMem acc accb →
    List.Forall₂ (fun c cb => cb.Mem c) cs csb →
    List.Forall₂ (fun dc dcb => dcb.Mem dc) dcs dcsb →
    List.Forall₂ PolyMem bs bsb →
    List.Forall₂ PolyMem dbs dbsb →
    PolyMem (drLinAux acc cs dcs bs dbs) (dbLinAux accb csb dcsb bsb dbsb)
  | _acc, _accb, [], _, [], _, _, _, _, _, hacc, _, _, _, _ => hacc
  | _acc, _accb, _ :: _, [], _ :: _, [], _, _, _, _, hacc, _, _, _, _ => hacc
  | _acc, _accb, _ :: _, _ :: _, _ :: _, _ :: _, [], _, [], _, hacc, _, _, _, _ => hacc
  | _acc, _accb, _ :: _, _ :: _, _ :: _, _ :: _, _ :: _, [], _ :: _, [], hacc, _, _, _, _ => hacc
  | acc, accb, c :: cs, dc :: dcs, cb :: csb, dcb :: dcsb,
      b :: bs, db :: dbs, bb :: bsb, dbb :: dbsb, hacc,
      List.Forall₂.cons hc hcs, List.Forall₂.cons hdc hdcs,
      List.Forall₂.cons hb hbs, List.Forall₂.cons hdb hdbs =>
    polyMem_dbLinAux
      (acc + (C dc * b + C c * db))
      (pAdd accb (pAdd (pScale dcb bb) (pScale cb dbb)))
      cs dcs csb dcsb bs dbs bsb dbsb
      (polyMem_add hacc (polyMem_add (polyMem_scale hdc hb) (polyMem_scale hc hdb)))
      hcs hdcs hbs hdbs

lemma polyMem_dbLin {cs dcs : List ℝ} {csb dcsb : List B224}
    {bs dbs : List ℝ[X]} {bsb dbsb : List (List B224)}
    (hcs : List.Forall₂ (fun c cb => cb.Mem c) cs csb)
    (hdcs : List.Forall₂ (fun dc dcb => dcb.Mem dc) dcs dcsb)
    (hbs : List.Forall₂ PolyMem bs bsb)
    (hdbs : List.Forall₂ PolyMem dbs dbsb) :
    PolyMem (drLin cs dcs bs dbs) (dbLin csb dcsb bsb dbsb) :=
  polyMem_dbLinAux 0 [] cs dcs csb dcsb bs dbs bsb dbsb polyMem_zero hcs hdcs hbs hdbs

lemma polyAnalyticAt_C_mul {n : ℕ} {f : VecN n → ℝ} {P : VecN n → ℝ[X]} {z : VecN n}
    (hf : AnalyticAt ℝ f z) (hP : PolyAnalyticAt n P z) :
    PolyAnalyticAt n (fun w => C (f w) * P w) z := by
  intro k
  have hfn : (fun w => (C (f w) * P w).coeff k) = fun w => f w * (P w).coeff k := by
    ext w; simp [coeff_C_mul]
  rw [hfn]
  exact hf.mul (hP k)

lemma polyAnalyticAt_rSubCoeff {n : ℕ} {P B : VecN n → ℝ[X]} {z : VecN n} (deg : ℕ)
    (hP : PolyAnalyticAt n P z) (hB : PolyAnalyticAt n B z) :
    PolyAnalyticAt n (fun w => rSubCoeff (P w) (B w) deg) z :=
  polyAnalyticAt_sub hP (polyAnalyticAt_C_mul (hP deg) hB)

lemma polyAnalyticAt_rLinAux {n : ℕ} {z : VecN n} :
    ∀ (acc : VecN n → ℝ[X]) (cs : List (VecN n → ℝ)) (bs : List (VecN n → ℝ[X])),
      PolyAnalyticAt n acc z →
      (∀ f ∈ cs, AnalyticAt ℝ f z) →
      (∀ P ∈ bs, PolyAnalyticAt n P z) →
      PolyAnalyticAt n (fun w => rLinAux (acc w) (cs.map (· w)) (bs.map (· w))) z
  | acc, [], _, hacc, _, _ => hacc
  | acc, _ :: _, [], hacc, _, _ => hacc
  | acc, c :: cs, b :: bs, hacc, hcs, hbs =>
    polyAnalyticAt_rLinAux (fun w => acc w + C (c w) * b w) cs bs
      (polyAnalyticAt_add hacc (polyAnalyticAt_C_mul (hcs c (by simp)) (hbs b (by simp))))
      (fun f hf => hcs f (by simp [hf]))
      (fun P hP => hbs P (by simp [hP]))

lemma polyAnalyticAt_rLin {n : ℕ} {z : VecN n}
    (cs : List (VecN n → ℝ)) (bs : List (VecN n → ℝ[X]))
    (hcs : ∀ f ∈ cs, AnalyticAt ℝ f z) (hbs : ∀ P ∈ bs, PolyAnalyticAt n P z) :
    PolyAnalyticAt n (fun w => rLin (cs.map (· w)) (bs.map (· w))) z :=
  polyAnalyticAt_rLinAux (fun _ => 0) cs bs (polyAnalyticAt_const 0 z) hcs hbs

lemma polyDiffAt_C_mul {n : ℕ} {f : VecN n → ℝ} {P : VecN n → ℝ[X]} {z : VecN n}
    {df : Fin n → ℝ} {dP : Fin n → ℝ[X]}
    (hf : PolyDiffAt n (fun w => C (f w)) z (fun j => C (df j)))
    (hP : PolyDiffAt n P z dP) :
    PolyDiffAt n (fun w => C (f w) * P w) z (fun j => C (df j) * P z + C (f z) * dP j) :=
  polyDiffAt_mul hf hP

lemma polyDiffAt_coeff_C {n : ℕ} {P : VecN n → ℝ[X]} {z : VecN n} {dP : Fin n → ℝ[X]}
    (deg : ℕ) (hP : PolyDiffAt n P z dP) :
    PolyDiffAt n (fun w => C ((P w).coeff deg)) z (fun j => C ((dP j).coeff deg)) := by
  intro k
  cases k with
  | zero =>
    have h1 : (fun w => (C ((P w).coeff deg)).coeff 0) = fun w => (P w).coeff deg := by
      ext w; simp [coeff_C]
    rw [h1]
    convert hP deg using 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp
  | succ k' =>
    have h1 : (fun w => (C ((P w).coeff deg)).coeff (k' + 1)) = fun _ => 0 := by
      ext w; simp
    rw [h1]
    have hsum : (∑ j : Fin n, ((C ((dP j).coeff deg)).coeff (k' + 1)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      simp
    rw [hsum]
    exact hasFDerivAt_const (0 : ℝ) z

lemma polyDiffAt_rSubCoeff {n : ℕ} {P B : VecN n → ℝ[X]} {z : VecN n} {dP dB : Fin n → ℝ[X]}
    (deg : ℕ) (hP : PolyDiffAt n P z dP) (hB : PolyDiffAt n B z dB) :
    PolyDiffAt n (fun w => rSubCoeff (P w) (B w) deg) z
      (fun j => dP j - (C ((dP j).coeff deg) * B z + C ((P z).coeff deg) * dB j)) :=
  polyDiffAt_sub hP (polyDiffAt_C_mul (polyDiffAt_coeff_C deg hP) hB)

lemma polyDiffAt_coord_C {n : ℕ} (i : Fin n) (z : VecN n) :
    PolyDiffAt n (fun w => C (w i)) z (fun j => C (if j = i then (1 : ℝ) else 0)) := by
  have h := polyDiffAt_coord i z
  convert h using 1
  ext j
  by_cases hij : j = i <;> simp [hij]

lemma polyDiffAt_rLinAux {n : ℕ} {z : VecN n} :
    ∀ (acc : VecN n → ℝ[X]) (dacc : Fin n → ℝ[X])
      (cs : List (VecN n → ℝ)) (dcs : List (Fin n → ℝ))
      (bs : List (VecN n → ℝ[X])) (dbs : List (Fin n → ℝ[X])),
      PolyDiffAt n acc z dacc →
      List.Forall₂ (fun f df => PolyDiffAt n (fun w => C (f w)) z (fun j => C (df j))) cs dcs →
      List.Forall₂ (fun P dP => PolyDiffAt n P z dP) bs dbs →
      PolyDiffAt n
        (fun w => rLinAux (acc w) (cs.map (· w)) (bs.map (· w))) z
        (fun j => drLinAux (dacc j) (cs.map (· z)) (dcs.map (· j)) (bs.map (· z)) (dbs.map (· j)))
  | _acc, _dacc, [], [], _, _, hacc, _, _ => hacc
  | _acc, _dacc, _ :: _, _ :: _, [], [], hacc, _, _ => hacc
  | acc, dacc, c :: cs, dc :: dcs, b :: bs, db :: dbs, hacc,
      List.Forall₂.cons hc hcs, List.Forall₂.cons hb hbs =>
    polyDiffAt_rLinAux
      (fun w => acc w + C (c w) * b w)
      (fun j => dacc j + (C (dc j) * b z + C (c z) * db j))
      cs dcs bs dbs
      (polyDiffAt_add hacc (polyDiffAt_C_mul hc hb))
      hcs hbs

lemma polyDiffAt_rLin {n : ℕ} {z : VecN n}
    (cs : List (VecN n → ℝ)) (dcs : List (Fin n → ℝ))
    (bs : List (VecN n → ℝ[X])) (dbs : List (Fin n → ℝ[X]))
    (hcs : List.Forall₂ (fun f df => PolyDiffAt n (fun w => C (f w)) z (fun j => C (df j))) cs dcs)
    (hbs : List.Forall₂ (fun P dP => PolyDiffAt n P z dP) bs dbs) :
    PolyDiffAt n
      (fun w => rLin (cs.map (· w)) (bs.map (· w))) z
      (fun j => drLin (cs.map (· z)) (dcs.map (· j)) (bs.map (· z)) (dbs.map (· j))) :=
  polyDiffAt_rLinAux (fun _ => 0) (fun _ => 0) cs dcs bs dbs (polyDiffAt_const 0 z) hcs hbs

private lemma natDegree_C_mul_le (c : ℝ) (P : ℝ[X]) : (C c * P).natDegree ≤ P.natDegree :=
  (natDegree_mul_le (p := C c) (q := P)).trans (by simp [natDegree_C])

private lemma natDegree_rLinAux_le (d : ℕ) :
    ∀ (acc : ℝ[X]) (cs : List ℝ) (bs : List ℝ[X]),
      acc.natDegree ≤ d → (∀ P ∈ bs, P.natDegree ≤ d) →
      (rLinAux acc cs bs).natDegree ≤ d
  | acc, [], _, hacc, _ => hacc
  | acc, _ :: _, [], hacc, _ => hacc
  | acc, c :: cs, b :: bs, hacc, hbs =>
    natDegree_rLinAux_le d (acc + C c * b) cs bs
      ((natDegree_add_le _ _).trans (max_le hacc ((natDegree_C_mul_le c b).trans (hbs b (by simp)))))
      (fun P hP => hbs P (by simp [hP]))

private lemma natDegree_rLin_le (d : ℕ) (cs : List ℝ) (bs : List ℝ[X])
    (hbs : ∀ P ∈ bs, P.natDegree ≤ d) : (rLin cs bs).natDegree ≤ d :=
  natDegree_rLinAux_le d 0 cs bs (by simp) hbs

private lemma rLinAux_mem_space (V : Space ℝ) :
    ∀ (acc : ℝ[X]) (cs : List ℝ) (bs : List ℝ[X]),
      acc ∈ V → (∀ P ∈ bs, P ∈ V) →
      rLinAux acc cs bs ∈ V
  | _acc, [], _, hacc, _ => hacc
  | _acc, _ :: _, [], hacc, _ => hacc
  | acc, c :: cs, b :: bs, hacc, hbs => by
    have hmul : C c * b = c • b := by rw [Algebra.smul_def]; rfl
    refine rLinAux_mem_space V (acc + C c * b) cs bs ?_ (fun P hP => hbs P (by simp [hP]))
    rw [hmul]
    exact V.add_mem hacc (V.smul_mem c (hbs b (by simp)))

private lemma rLin_mem_space (V : Space ℝ) (cs : List ℝ) (bs : List ℝ[X])
    (hbs : ∀ P ∈ bs, P ∈ V) :
    rLin cs bs ∈ V :=
  rLinAux_mem_space V 0 cs bs V.zero_mem hbs

/-! ### 2. Center, Target, Box Radius, and Real 8-Gate Polynomial Map -/

noncomputable def z0_55 : VecN 55 :=
  fun i => (listGetInt center55 i.val : ℝ) / U224R

noncomputable def yStar55 : VecN 55 :=
  fun _ => 0

noncomputable def R55 : ℝ := (2 : ℝ) ^ (-(40 : ℤ))

def boxRad55 : Int := (2 : Int) ^ (224 - 40)

structure RealPart1_55 where
  Q : ℝ[X]
  R : ℝ[X]
  H0 : ℝ[X]
  H1 : ℝ[X]
  H2 : ℝ[X]
  H : ℝ[X]
  T : ℝ[X]
  M : ℝ[X]
  F : ℝ[X]
  G : ℝ[X]
  L : ℝ[X]

structure RealPart2_55 where
  P : ℝ[X]
  D : ℝ[X]
  last : ℝ[X]
  out : ℝ[X]

noncomputable def evalReal55Part1 (z : VecN 55) : RealPart1_55 :=
  let t := z ⟨0, by omega⟩
  let a := z ⟨1, by omega⟩
  let c := z ⟨2, by omega⟩
  let d := z ⟨3, by omega⟩
  let b := z ⟨4, by omega⟩
  let u := z ⟨5, by omega⟩
  let v := z ⟨6, by omega⟩
  let X1 : ℝ[X] := X ^ 1
  let X2 : ℝ[X] := X ^ 2
  let Q : ℝ[X] := X2 * (X2 + C t * X1)
  let R : ℝ[X] := X1 * (Q + C (a + t * t) * X2) - C t * Q
  let H0 : ℝ[X] := (R + C c * Q + C u * X1) * (R + C d * Q + C b * X2 + C v * X1)
  let H1 : ℝ[X] := rSubCoeff H0 R 5
  let H2 : ℝ[X] := rSubCoeff H1 Q 4
  let H : ℝ[X] := rSubCoeff H2 X2 2
  let W : List ℝ[X] := [R, Q, X2, X1]
  let V : List ℝ[X] := [H, R, Q, X2, X1]
  let z7_11 : List ℝ := [z ⟨7, by omega⟩, z ⟨8, by omega⟩, z ⟨9, by omega⟩, z ⟨10, by omega⟩]
  let z11_14 : List ℝ := [z ⟨11, by omega⟩, z ⟨12, by omega⟩, z ⟨13, by omega⟩]
  let z14_19 : List ℝ := [z ⟨14, by omega⟩, z ⟨15, by omega⟩, z ⟨16, by omega⟩, z ⟨17, by omega⟩, z ⟨18, by omega⟩]
  let z19_24 : List ℝ := [z ⟨19, by omega⟩, z ⟨20, by omega⟩, z ⟨21, by omega⟩, z ⟨22, by omega⟩, z ⟨23, by omega⟩]
  let z24_29 : List ℝ := [z ⟨24, by omega⟩, z ⟨25, by omega⟩, z ⟨26, by omega⟩, z ⟨27, by omega⟩, z ⟨28, by omega⟩]
  let z29_33 : List ℝ := [z ⟨29, by omega⟩, z ⟨30, by omega⟩, z ⟨31, by omega⟩, z ⟨32, by omega⟩]
  let T : ℝ[X] := (H + rLin z7_11 W) * (R + rLin z11_14 [Q, X2, X1])
  let M : ℝ[X] := T + rLin z14_19 V
  let F : ℝ[X] := rLin z19_24 V
  let G : ℝ[X] := rLin z24_29 V
  let L : ℝ[X] := H + rLin z29_33 W
  ⟨Q, R, H0, H1, H2, H, T, M, F, G, L⟩

noncomputable def evalReal55Part2 (z : VecN 55) (p1 : RealPart1_55) : RealPart2_55 :=
  let one : ℝ[X] := X ^ 0
  let X1 : ℝ[X] := X ^ 1
  let X2 : ℝ[X] := X ^ 2
  let P : ℝ[X] := p1.M * p1.M + p1.L * p1.L - p1.F * p1.F - p1.G * p1.G
  let D : ℝ[X] := p1.M * p1.L - p1.F * p1.G
  let z33_40 : List ℝ :=
    [z ⟨33, by omega⟩, z ⟨34, by omega⟩, z ⟨35, by omega⟩, z ⟨36, by omega⟩,
     z ⟨37, by omega⟩, z ⟨38, by omega⟩, z ⟨39, by omega⟩]
  let z40_46 : List ℝ :=
    [z ⟨40, by omega⟩, z ⟨41, by omega⟩, z ⟨42, by omega⟩, z ⟨43, by omega⟩,
     z ⟨44, by omega⟩, z ⟨45, by omega⟩]
  let z46_55 : List ℝ :=
    [z ⟨46, by omega⟩, z ⟨47, by omega⟩, z ⟨48, by omega⟩, z ⟨49, by omega⟩,
     z ⟨50, by omega⟩, z ⟨51, by omega⟩, z ⟨52, by omega⟩, z ⟨53, by omega⟩, z ⟨54, by omega⟩]
  let last : ℝ[X] :=
    (P + rLin z33_40 [D, p1.T, p1.H, p1.R, p1.Q, X2, X1]) *
    (D + rLin z40_46 [p1.T, p1.H, p1.R, p1.Q, X2, X1])
  let out : ℝ[X] := last + rLin z46_55 [P, D, p1.T, p1.H, p1.R, p1.Q, X2, X1, one]
  ⟨P, D, last, out⟩

noncomputable def eight55Poly (z : VecN 55) : ℝ[X] :=
  (evalReal55Part2 z (evalReal55Part1 z)).out

noncomputable def eight55Map (z : VecN 55) : VecN 55 :=
  fun i => (eight55Poly z).coeff i.val

/-! ### 3. Monic Degree-55 Property and 8-Multiplication Budget Proof -/

private lemma natDegree_add_le_of {d : ℕ} {P Q : ℝ[X]}
    (hP : P.natDegree ≤ d) (hQ : Q.natDegree ≤ d) : (P + Q).natDegree ≤ d :=
  (natDegree_add_le P Q).trans (max_le hP hQ)

private lemma natDegree_sub_le_of {d : ℕ} {P Q : ℝ[X]}
    (hP : P.natDegree ≤ d) (hQ : Q.natDegree ≤ d) : (P - Q).natDegree ≤ d :=
  (natDegree_sub_le P Q).trans (max_le hP hQ)

private lemma natDegree_mul_le_of {d1 d2 : ℕ} {P Q : ℝ[X]}
    (hP : P.natDegree ≤ d1) (hQ : Q.natDegree ≤ d2) : (P * Q).natDegree ≤ d1 + d2 :=
  (natDegree_mul_le (p := P) (q := Q)).trans (Nat.add_le_add hP hQ)

private lemma natDegree_rSubCoeff_le {d : ℕ} {P B : ℝ[X]} (deg : ℕ)
    (hP : P.natDegree ≤ d) (hB : B.natDegree ≤ d) : (rSubCoeff P B deg).natDegree ≤ d :=
  natDegree_sub_le_of hP ((natDegree_C_mul_le _ _).trans hB)

private lemma coeff_eq_zero_of_le {P : ℝ[X]} {d k : ℕ} (hP : P.natDegree ≤ d) (hdk : d < k) :
    P.coeff k = 0 :=
  coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hP hdk)

private lemma coeff_mul_top {P Q : ℝ[X]} {d1 d2 : ℕ}
    (hP : P.natDegree ≤ d1) (hQ : Q.natDegree ≤ d2) :
    (P * Q).coeff (d1 + d2) = P.coeff d1 * Q.coeff d2 := by
  rw [coeff_mul]
  rw [Finset.sum_eq_single (d1, d2)]
  · intro ij hij hne
    rw [Finset.mem_antidiagonal] at hij
    by_cases h1 : d1 < ij.1
    · rw [coeff_eq_zero_of_le hP h1, zero_mul]
    · have hneq : ij.1 ≠ d1 ∨ ij.2 ≠ d2 := by
        by_contra hcon; push Not at hcon; exact hne (Prod.ext hcon.1 hcon.2)
      have h2 : d2 < ij.2 := by omega
      rw [coeff_eq_zero_of_le hQ h2, mul_zero]
  · intro hmem
    exfalso; apply hmem; simp [Finset.mem_antidiagonal]

theorem eight55Poly_natDegree_le_and_coeff_55 (z : VecN 55) :
    (eight55Poly z).natDegree ≤ 55 ∧ (eight55Poly z).coeff 55 = 1 := by
  dsimp only [eight55Poly, evalReal55Part2, evalReal55Part1]
  set X0 : ℝ[X] := X ^ 0
  set X1 : ℝ[X] := X ^ 1
  set X2 : ℝ[X] := X ^ 2
  have hX0d : X0.natDegree ≤ 0 := by simp [X0]
  have hX1d : X1.natDegree ≤ 1 := by simp [X1]
  have hX2d : X2.natDegree ≤ 2 := by simp [X2]
  have hX1c : X1.coeff 1 = 1 := by simp [X1]
  have hX2c : X2.coeff 2 = 1 := by simp [X2]
  set Q : ℝ[X] := X2 * (X2 + C (z ⟨0, by omega⟩) * X1)
  have hQd : Q.natDegree ≤ 4 :=
    natDegree_mul_le_of hX2d (natDegree_add_le_of hX2d ((natDegree_C_mul_le _ _).trans (by omega)))
  have hQc : Q.coeff 4 = 1 := by
    have h2 : (X2 + C (z ⟨0, by omega⟩) * X1).natDegree ≤ 2 :=
      natDegree_add_le_of hX2d ((natDegree_C_mul_le _ _).trans (by omega))
    rw [show (4 : ℕ) = 2 + 2 by omega, coeff_mul_top hX2d h2]
    have hc0 : (C (z ⟨0, by omega⟩) * X1).coeff 2 = 0 :=
      coeff_eq_zero_of_le ((natDegree_C_mul_le _ _).trans hX1d) (by omega)
    rw [coeff_add, hX2c, hc0, add_zero, one_mul]
  set R : ℝ[X] := X1 * (Q + C (z ⟨1, by omega⟩ + z ⟨0, by omega⟩ * z ⟨0, by omega⟩) * X2) -
      C (z ⟨0, by omega⟩) * Q
  have hRd : R.natDegree ≤ 5 :=
    natDegree_sub_le_of
      (natDegree_mul_le_of hX1d (natDegree_add_le_of hQd ((natDegree_C_mul_le _ _).trans (by omega))))
      ((natDegree_C_mul_le _ _).trans (by omega))
  have hRc : R.coeff 5 = 1 := by
    have h4 : (Q + C (z ⟨1, by omega⟩ + z ⟨0, by omega⟩ * z ⟨0, by omega⟩) * X2).natDegree ≤ 4 :=
      natDegree_add_le_of hQd ((natDegree_C_mul_le _ _).trans (by omega))
    have hcR1 : (X1 * (Q + C (z ⟨1, by omega⟩ + z ⟨0, by omega⟩ * z ⟨0, by omega⟩) * X2)).coeff 5 = 1 := by
      rw [show (5 : ℕ) = 1 + 4 by omega, coeff_mul_top hX1d h4]
      have hc0 : (C (z ⟨1, by omega⟩ + z ⟨0, by omega⟩ * z ⟨0, by omega⟩) * X2).coeff 4 = 0 :=
        coeff_eq_zero_of_le ((natDegree_C_mul_le _ _).trans hX2d) (by omega)
      rw [coeff_add, hQc, hc0, add_zero, hX1c, one_mul]
    have hcR2 : (C (z ⟨0, by omega⟩) * Q).coeff 5 = 0 :=
      coeff_eq_zero_of_le ((natDegree_C_mul_le _ _).trans hQd) (by omega)
    rw [show R.coeff 5 = (X1 * (Q + C (z ⟨1, by omega⟩ + z ⟨0, by omega⟩ * z ⟨0, by omega⟩) * X2)).coeff 5 - (C (z ⟨0, by omega⟩) * Q).coeff 5 from coeff_sub _ _ 5, hcR1, hcR2, sub_zero]
  set H0 : ℝ[X] := (R + C (z ⟨2, by omega⟩) * Q + C (z ⟨5, by omega⟩) * X1) *
    (R + C (z ⟨3, by omega⟩) * Q + C (z ⟨4, by omega⟩) * X2 + C (z ⟨6, by omega⟩) * X1)
  have hHA : (R + C (z ⟨2, by omega⟩) * Q + C (z ⟨5, by omega⟩) * X1).natDegree ≤ 5 :=
    natDegree_add_le_of (natDegree_add_le_of hRd ((natDegree_C_mul_le _ _).trans (by omega)))
      ((natDegree_C_mul_le _ _).trans (by omega))
  have hHB : (R + C (z ⟨3, by omega⟩) * Q + C (z ⟨4, by omega⟩) * X2 + C (z ⟨6, by omega⟩) * X1).natDegree ≤ 5 :=
    natDegree_add_le_of
      (natDegree_add_le_of (natDegree_add_le_of hRd ((natDegree_C_mul_le _ _).trans (by omega)))
        ((natDegree_C_mul_le _ _).trans (by omega)))
      ((natDegree_C_mul_le _ _).trans (by omega))
  have hH0d : H0.natDegree ≤ 10 := natDegree_mul_le_of hHA hHB
  have hH0c : H0.coeff 10 = 1 := by
    rw [show (10 : ℕ) = 5 + 5 by omega, coeff_mul_top hHA hHB]
    have hQ5 : (C (z ⟨2, by omega⟩) * Q).coeff 5 = 0 := coeff_eq_zero_of_le ((natDegree_C_mul_le _ _).trans hQd) (by omega)
    have hQ5' : (C (z ⟨3, by omega⟩) * Q).coeff 5 = 0 := coeff_eq_zero_of_le ((natDegree_C_mul_le _ _).trans hQd) (by omega)
    have hX1_5 : (C (z ⟨5, by omega⟩) * X1).coeff 5 = 0 := coeff_eq_zero_of_le ((natDegree_C_mul_le _ _).trans hX1d) (by omega)
    have hX1_5' : (C (z ⟨6, by omega⟩) * X1).coeff 5 = 0 := coeff_eq_zero_of_le ((natDegree_C_mul_le _ _).trans hX1d) (by omega)
    have hX2_5 : (C (z ⟨4, by omega⟩) * X2).coeff 5 = 0 := coeff_eq_zero_of_le ((natDegree_C_mul_le _ _).trans hX2d) (by omega)
    rw [coeff_add, coeff_add, coeff_add, coeff_add, coeff_add, hRc, hQ5, hQ5', hX1_5, hX1_5', hX2_5]
    norm_num
  set H1 : ℝ[X] := rSubCoeff H0 R 5
  set H2 : ℝ[X] := rSubCoeff H1 Q 4
  set H : ℝ[X] := rSubCoeff H2 X2 2
  have hH1d : H1.natDegree ≤ 10 := natDegree_rSubCoeff_le 5 hH0d (by omega)
  have hH2d : H2.natDegree ≤ 10 := natDegree_rSubCoeff_le 4 hH1d (by omega)
  have hHd : H.natDegree ≤ 10 := natDegree_rSubCoeff_le 2 hH2d (by omega)
  have hHc : H.coeff 10 = 1 := by
    have h1 : (C (H0.coeff 5) * R).coeff 10 = 0 := coeff_eq_zero_of_le ((natDegree_C_mul_le _ _).trans hRd) (by omega)
    have h2 : (C (H1.coeff 4) * Q).coeff 10 = 0 := coeff_eq_zero_of_le ((natDegree_C_mul_le _ _).trans hQd) (by omega)
    have h3 : (C (H2.coeff 2) * X2).coeff 10 = 0 := coeff_eq_zero_of_le ((natDegree_C_mul_le _ _).trans hX2d) (by omega)
    rw [show H.coeff 10 = H2.coeff 10 - (C (H2.coeff 2) * X2).coeff 10 from coeff_sub _ _ 10,
        show H2.coeff 10 = H1.coeff 10 - (C (H1.coeff 4) * Q).coeff 10 from coeff_sub _ _ 10,
        show H1.coeff 10 = H0.coeff 10 - (C (H0.coeff 5) * R).coeff 10 from coeff_sub _ _ 10,
        hH0c, h1, h2, h3]
    norm_num
  have hWd : ∀ P ∈ ([R, Q, X2, X1] : List ℝ[X]), P.natDegree ≤ 5 := by
    intro P hP; rcases List.mem_cons.mp hP with rfl | hP
    · exact hRd
    · rcases List.mem_cons.mp hP with rfl | hP
      · omega
      · rcases List.mem_cons.mp hP with rfl | hP
        · omega
        · rcases List.mem_cons.mp hP with rfl | hP
          · omega
          · cases hP
  have hW1d : ∀ P ∈ ([Q, X2, X1] : List ℝ[X]), P.natDegree ≤ 4 := by
    intro P hP; rcases List.mem_cons.mp hP with rfl | hP
    · exact hQd
    · rcases List.mem_cons.mp hP with rfl | hP
      · omega
      · rcases List.mem_cons.mp hP with rfl | hP
        · omega
        · cases hP
  have hVd : ∀ P ∈ ([H, R, Q, X2, X1] : List ℝ[X]), P.natDegree ≤ 10 := by
    intro P hP; rcases List.mem_cons.mp hP with rfl | hP
    · exact hHd
    · exact (hWd P hP).trans (by omega)
  set linT1 := rLin [z ⟨7, by omega⟩, z ⟨8, by omega⟩, z ⟨9, by omega⟩, z ⟨10, by omega⟩] [R, Q, X2, X1]
  set linT2 := rLin [z ⟨11, by omega⟩, z ⟨12, by omega⟩, z ⟨13, by omega⟩] [Q, X2, X1]
  have hlinT1d : linT1.natDegree ≤ 5 := natDegree_rLin_le 5 _ _ hWd
  have hlinT2d : linT2.natDegree ≤ 4 := natDegree_rLin_le 4 _ _ hW1d
  set T := (H + linT1) * (R + linT2)
  have hTA : (H + linT1).natDegree ≤ 10 := natDegree_add_le_of hHd (hlinT1d.trans (by omega))
  have hTB : (R + linT2).natDegree ≤ 5 := natDegree_add_le_of hRd (hlinT2d.trans (by omega))
  have hTd : T.natDegree ≤ 15 := natDegree_mul_le_of hTA hTB
  have hTc : T.coeff 15 = 1 := by
    rw [show (15 : ℕ) = 10 + 5 by omega, coeff_mul_top hTA hTB]
    have h1 : linT1.coeff 10 = 0 := coeff_eq_zero_of_le hlinT1d (by omega)
    have h2 : linT2.coeff 5 = 0 := coeff_eq_zero_of_le hlinT2d (by omega)
    simp [hHc, hRc, h1, h2]
  set linM := rLin [z ⟨14, by omega⟩, z ⟨15, by omega⟩, z ⟨16, by omega⟩, z ⟨17, by omega⟩, z ⟨18, by omega⟩] [H, R, Q, X2, X1]
  set M := T + linM
  set F := rLin [z ⟨19, by omega⟩, z ⟨20, by omega⟩, z ⟨21, by omega⟩, z ⟨22, by omega⟩, z ⟨23, by omega⟩] [H, R, Q, X2, X1]
  set G := rLin [z ⟨24, by omega⟩, z ⟨25, by omega⟩, z ⟨26, by omega⟩, z ⟨27, by omega⟩, z ⟨28, by omega⟩] [H, R, Q, X2, X1]
  set linL := rLin [z ⟨29, by omega⟩, z ⟨30, by omega⟩, z ⟨31, by omega⟩, z ⟨32, by omega⟩] [R, Q, X2, X1]
  set L := H + linL
  have hlinMd : linM.natDegree ≤ 10 := natDegree_rLin_le 10 _ _ hVd
  have hMd : M.natDegree ≤ 15 := natDegree_add_le_of hTd (hlinMd.trans (by omega))
  have hMc : M.coeff 15 = 1 := by
    have h1 : linM.coeff 15 = 0 := coeff_eq_zero_of_le hlinMd (by omega)
    simp [M, hTc, h1]
  have hFd : F.natDegree ≤ 10 := natDegree_rLin_le 10 _ _ hVd
  have hGd : G.natDegree ≤ 10 := natDegree_rLin_le 10 _ _ hVd
  have hlinLd : linL.natDegree ≤ 5 := natDegree_rLin_le 5 _ _ hWd
  have hLd : L.natDegree ≤ 10 := natDegree_add_le_of hHd (hlinLd.trans (by omega))
  have hLc : L.coeff 10 = 1 := by
    have h1 : linL.coeff 10 = 0 := coeff_eq_zero_of_le hlinLd (by omega)
    simp [L, hHc, h1]
  set P := M * M + L * L - F * F - G * G
  set D := M * L - F * G
  have hPd : P.natDegree ≤ 30 :=
    natDegree_sub_le_of
      (natDegree_sub_le_of
        (natDegree_add_le_of (natDegree_mul_le_of hMd hMd) ((natDegree_mul_le_of hLd hLd).trans (by omega)))
        ((natDegree_mul_le_of hFd hFd).trans (by omega)))
      ((natDegree_mul_le_of hGd hGd).trans (by omega))
  have hPc : P.coeff 30 = 1 := by
    have h1 : (M * M).coeff 30 = 1 := by
      rw [show (30 : ℕ) = 15 + 15 by omega, coeff_mul_top hMd hMd, hMc]; norm_num
    have h2 : (L * L).coeff 30 = 0 := coeff_eq_zero_of_le (natDegree_mul_le_of hLd hLd) (by omega)
    have h3 : (F * F).coeff 30 = 0 := coeff_eq_zero_of_le (natDegree_mul_le_of hFd hFd) (by omega)
    have h4 : (G * G).coeff 30 = 0 := coeff_eq_zero_of_le (natDegree_mul_le_of hGd hGd) (by omega)
    simp [P, h1, h2, h3, h4]
  have hDd : D.natDegree ≤ 25 :=
    natDegree_sub_le_of (natDegree_mul_le_of hMd hLd) ((natDegree_mul_le_of hFd hGd).trans (by omega))
  have hDc : D.coeff 25 = 1 := by
    have h1 : (M * L).coeff 25 = 1 := by
      rw [show (25 : ℕ) = 15 + 10 by omega, coeff_mul_top hMd hLd, hMc, hLc]; norm_num
    have h2 : (F * G).coeff 25 = 0 := coeff_eq_zero_of_le (natDegree_mul_le_of hFd hGd) (by omega)
    simp [D, h1, h2]
  have hB33d : ∀ B ∈ ([D, T, H, R, Q, X2, X1] : List ℝ[X]), B.natDegree ≤ 25 := by
    intro B hB; rcases List.mem_cons.mp hB with rfl | hB
    · exact hDd
    · rcases List.mem_cons.mp hB with rfl | hB
      · exact hTd.trans (by omega)
      · exact (hVd B hB).trans (by omega)
  have hB40d : ∀ B ∈ ([T, H, R, Q, X2, X1] : List ℝ[X]), B.natDegree ≤ 15 := by
    intro B hB; rcases List.mem_cons.mp hB with rfl | hB
    · exact hTd
    · exact (hVd B hB).trans (by omega)
  have hB46d : ∀ B ∈ ([P, D, T, H, R, Q, X2, X1, X0] : List ℝ[X]), B.natDegree ≤ 30 := by
    intro B hB; rcases List.mem_cons.mp hB with rfl | hB
    · exact hPd
    · rcases List.mem_cons.mp hB with rfl | hB
      · exact hDd.trans (by omega)
      · rcases List.mem_cons.mp hB with rfl | hB
        · exact hTd.trans (by omega)
        · rcases List.mem_cons.mp hB with rfl | hB
          · exact hHd.trans (by omega)
          · rcases List.mem_cons.mp hB with rfl | hB
            · exact hRd.trans (by omega)
            · rcases List.mem_cons.mp hB with rfl | hB
              · exact hQd.trans (by omega)
              · rcases List.mem_cons.mp hB with rfl | hB
                · exact hX2d.trans (by omega)
                · rcases List.mem_cons.mp hB with rfl | hB
                  · exact hX1d.trans (by omega)
                  · rcases List.mem_cons.mp hB with rfl | hB
                    · exact hX0d.trans (by omega)
                    · cases hB
  set lin33 := rLin [z ⟨33, by omega⟩, z ⟨34, by omega⟩, z ⟨35, by omega⟩, z ⟨36, by omega⟩,
    z ⟨37, by omega⟩, z ⟨38, by omega⟩, z ⟨39, by omega⟩] [D, T, H, R, Q, X2, X1]
  set lin40 := rLin [z ⟨40, by omega⟩, z ⟨41, by omega⟩, z ⟨42, by omega⟩, z ⟨43, by omega⟩,
    z ⟨44, by omega⟩, z ⟨45, by omega⟩] [T, H, R, Q, X2, X1]
  set lin46 := rLin [z ⟨46, by omega⟩, z ⟨47, by omega⟩, z ⟨48, by omega⟩, z ⟨49, by omega⟩,
    z ⟨50, by omega⟩, z ⟨51, by omega⟩, z ⟨52, by omega⟩, z ⟨53, by omega⟩, z ⟨54, by omega⟩]
    [P, D, T, H, R, Q, X2, X1, X0]
  have hlin33d : lin33.natDegree ≤ 25 := natDegree_rLin_le 25 _ _ hB33d
  have hlin40d : lin40.natDegree ≤ 15 := natDegree_rLin_le 15 _ _ hB40d
  have hlin46d : lin46.natDegree ≤ 30 := natDegree_rLin_le 30 _ _ hB46d
  have hLA : (P + lin33).natDegree ≤ 30 := natDegree_add_le_of hPd (hlin33d.trans (by omega))
  have hLB : (D + lin40).natDegree ≤ 25 := natDegree_add_le_of hDd (hlin40d.trans (by omega))
  have hlastd : ((P + lin33) * (D + lin40)).natDegree ≤ 55 := natDegree_mul_le_of hLA hLB
  refine ⟨natDegree_add_le_of hlastd (hlin46d.trans (by omega)), ?_⟩
  have hlastc : ((P + lin33) * (D + lin40)).coeff 55 = 1 := by
    rw [show (55 : ℕ) = 30 + 25 by omega, coeff_mul_top hLA hLB]
    have h1 : lin33.coeff 30 = 0 := coeff_eq_zero_of_le hlin33d (by omega)
    have h2 : lin40.coeff 25 = 0 := coeff_eq_zero_of_le hlin40d (by omega)
    simp [hPc, hDc, h1, h2]
  have hlin46c : lin46.coeff 55 = 0 := coeff_eq_zero_of_le hlin46d (by omega)
  simp [hlastc, hlin46c]

theorem eight55Poly_natDegree_le (z : VecN 55) : (eight55Poly z).natDegree ≤ 55 :=
  (eight55Poly_natDegree_le_and_coeff_55 z).1

theorem eight55Poly_coeff_55 (z : VecN 55) : (eight55Poly z).coeff 55 = 1 :=
  (eight55Poly_natDegree_le_and_coeff_55 z).2

/-- Every output of `eight55Poly` is computed in 8 real nonscalar multiplications. -/
theorem eight55Poly_computes (z : VecN 55) : Computes (inputs ℝ) 8 (eight55Poly z) := by
  dsimp only [eight55Poly, evalReal55Part2, evalReal55Part1]
  set t := z ⟨0, by omega⟩
  set a := z ⟨1, by omega⟩
  set c := z ⟨2, by omega⟩
  set d := z ⟨3, by omega⟩
  set b := z ⟨4, by omega⟩
  set u := z ⟨5, by omega⟩
  set v := z ⟨6, by omega⟩
  set X0 : ℝ[X] := X ^ 0
  set X1 : ℝ[X] := X ^ 1
  set X2 : ℝ[X] := X ^ 2
  set Q : ℝ[X] := X2 * (X2 + C t * X1)
  set R_raw : ℝ[X] := X1 * (Q + C (a + t * t) * X2)
  set R : ℝ[X] := R_raw - C t * Q
  set H0 : ℝ[X] := (R + C c * Q + C u * X1) * (R + C d * Q + C b * X2 + C v * X1)
  set H1 : ℝ[X] := rSubCoeff H0 R 5
  set H2 : ℝ[X] := rSubCoeff H1 Q 4
  set H : ℝ[X] := rSubCoeff H2 X2 2
  set T : ℝ[X] :=
    (H + rLin [z ⟨7, by omega⟩, z ⟨8, by omega⟩, z ⟨9, by omega⟩, z ⟨10, by omega⟩] [R, Q, X2, X1]) *
    (R + rLin [z ⟨11, by omega⟩, z ⟨12, by omega⟩, z ⟨13, by omega⟩] [Q, X2, X1])
  set M : ℝ[X] := T + rLin [z ⟨14, by omega⟩, z ⟨15, by omega⟩, z ⟨16, by omega⟩, z ⟨17, by omega⟩, z ⟨18, by omega⟩] [H, R, Q, X2, X1]
  set F : ℝ[X] := rLin [z ⟨19, by omega⟩, z ⟨20, by omega⟩, z ⟨21, by omega⟩, z ⟨22, by omega⟩, z ⟨23, by omega⟩] [H, R, Q, X2, X1]
  set G : ℝ[X] := rLin [z ⟨24, by omega⟩, z ⟨25, by omega⟩, z ⟨26, by omega⟩, z ⟨27, by omega⟩, z ⟨28, by omega⟩] [H, R, Q, X2, X1]
  set L : ℝ[X] := H + rLin [z ⟨29, by omega⟩, z ⟨30, by omega⟩, z ⟨31, by omega⟩, z ⟨32, by omega⟩] [R, Q, X2, X1]
  set U1 : ℝ[X] := (M + L + F + G) * (M + L - F - G)
  set U2 : ℝ[X] := (M - L + F - G) * (M - L - F + G)
  set P : ℝ[X] := M * M + L * L - F * F - G * G
  set D : ℝ[X] := M * L - F * G
  set last : ℝ[X] :=
    (P + rLin [z ⟨33, by omega⟩, z ⟨34, by omega⟩, z ⟨35, by omega⟩, z ⟨36, by omega⟩,
      z ⟨37, by omega⟩, z ⟨38, by omega⟩, z ⟨39, by omega⟩] [D, T, H, R, Q, X2, X1]) *
    (D + rLin [z ⟨40, by omega⟩, z ⟨41, by omega⟩, z ⟨42, by omega⟩, z ⟨43, by omega⟩,
      z ⟨44, by omega⟩, z ⟨45, by omega⟩] [T, H, R, Q, X2, X1])
  have hC : ∀ {V : Space ℝ} (k : ℝ) {p : ℝ[X]}, p ∈ V → C k * p ∈ V := fun {V} k {p} hp => by
    rw [show C k * p = k • p by rw [Algebra.smul_def]; rfl]; exact V.smul_mem k hp
  have hL : ∀ {V : Space ℝ} {p q : ℝ[X]}, p ∈ V → p ∈ V ⊔ Submodule.span ℝ {q} :=
    fun hp => Submodule.mem_sup_left hp
  have hR : ∀ {V : Space ℝ} {q : ℝ[X]}, q ∈ V ⊔ Submodule.span ℝ {q} :=
    Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  -- Gate 1: X2 = X1 * X1
  have hX0_0 : X0 ∈ inputs ℝ := by simp only [X0, pow_zero]; exact Submodule.subset_span (by simp)
  have hX1_0 : X1 ∈ inputs ℝ := by simp only [X1, pow_one]; exact Submodule.subset_span (by simp)
  refine Computes.gate hX1_0 hX1_0 ?_
  let V1 : Space ℝ := inputs ℝ ⊔ Submodule.span ℝ {X1 * X1}
  have hX0_1 : X0 ∈ V1 := hL hX0_0
  have hX1_1 : X1 ∈ V1 := hL hX1_0
  have hX2_1 : X2 ∈ V1 := by
    have : X2 = X1 * X1 := by simp [X1, X2, sq]
    rw [this]; exact hR
  -- Gate 2: Q = X2 * (X2 + C t * X1)
  have hQ_r : X2 + C t * X1 ∈ V1 := V1.add_mem hX2_1 (hC t hX1_1)
  refine Computes.gate hX2_1 hQ_r ?_
  let V2 : Space ℝ := V1 ⊔ Submodule.span ℝ {Q}
  have hX0_2 : X0 ∈ V2 := hL hX0_1
  have hX1_2 : X1 ∈ V2 := hL hX1_1
  have hX2_2 : X2 ∈ V2 := hL hX2_1
  have hQ_2 : Q ∈ V2 := hR
  -- Gate 3: R_raw = X1 * (Q + C (a + t*t) * X2)
  have hR_r : Q + C (a + t * t) * X2 ∈ V2 := V2.add_mem hQ_2 (hC _ hX2_2)
  refine Computes.gate hX1_2 hR_r ?_
  let V3 : Space ℝ := V2 ⊔ Submodule.span ℝ {R_raw}
  have hX0_3 : X0 ∈ V3 := hL hX0_2
  have hX1_3 : X1 ∈ V3 := hL hX1_2
  have hX2_3 : X2 ∈ V3 := hL hX2_2
  have hQ_3 : Q ∈ V3 := hL hQ_2
  have hR_3 : R ∈ V3 := V3.sub_mem hR (hC t hQ_3)
  -- Gate 4: H0
  have hHA_3 : R + C c * Q + C u * X1 ∈ V3 := V3.add_mem (V3.add_mem hR_3 (hC c hQ_3)) (hC u hX1_3)
  have hHB_3 : R + C d * Q + C b * X2 + C v * X1 ∈ V3 :=
    V3.add_mem (V3.add_mem (V3.add_mem hR_3 (hC d hQ_3)) (hC b hX2_3)) (hC v hX1_3)
  refine Computes.gate hHA_3 hHB_3 ?_
  let V4 : Space ℝ := V3 ⊔ Submodule.span ℝ {H0}
  have hX0_4 : X0 ∈ V4 := hL hX0_3
  have hX1_4 : X1 ∈ V4 := hL hX1_3
  have hX2_4 : X2 ∈ V4 := hL hX2_3
  have hQ_4 : Q ∈ V4 := hL hQ_3
  have hR_4 : R ∈ V4 := hL hR_3
  have hH0_4 : H0 ∈ V4 := hR
  have hH1_4 : H1 ∈ V4 := V4.sub_mem hH0_4 (hC _ hR_4)
  have hH2_4 : H2 ∈ V4 := V4.sub_mem hH1_4 (hC _ hQ_4)
  have hH_4 : H ∈ V4 := V4.sub_mem hH2_4 (hC _ hX2_4)
  -- Gate 5: T
  have hW_4 : ∀ p ∈ ([R, Q, X2, X1] : List ℝ[X]), p ∈ V4 := by
    intro p hp; rcases List.mem_cons.mp hp with rfl | hp
    · exact hR_4
    · rcases List.mem_cons.mp hp with rfl | hp
      · exact hQ_4
      · rcases List.mem_cons.mp hp with rfl | hp
        · exact hX2_4
        · rcases List.mem_cons.mp hp with rfl | hp
          · exact hX1_4
          · cases hp
  have hTA_4 : H + rLin [z ⟨7, by omega⟩, z ⟨8, by omega⟩, z ⟨9, by omega⟩, z ⟨10, by omega⟩] [R, Q, X2, X1] ∈ V4 :=
    V4.add_mem hH_4 (rLin_mem_space V4 _ _ hW_4)
  have hTB_4 : R + rLin [z ⟨11, by omega⟩, z ⟨12, by omega⟩, z ⟨13, by omega⟩] [Q, X2, X1] ∈ V4 :=
    V4.add_mem hR_4 (rLin_mem_space V4 _ _ (fun p hp => hW_4 p (List.mem_cons_of_mem R hp)))
  refine Computes.gate hTA_4 hTB_4 ?_
  let V5 : Space ℝ := V4 ⊔ Submodule.span ℝ {T}
  have hX0_5 : X0 ∈ V5 := hL hX0_4
  have hX1_5 : X1 ∈ V5 := hL hX1_4
  have hX2_5 : X2 ∈ V5 := hL hX2_4
  have hQ_5 : Q ∈ V5 := hL hQ_4
  have hR_5 : R ∈ V5 := hL hR_4
  have hH_5 : H ∈ V5 := hL hH_4
  have hT_5 : T ∈ V5 := hR
  have hV_5 : ∀ p ∈ ([H, R, Q, X2, X1] : List ℝ[X]), p ∈ V5 := by
    intro p hp; rcases List.mem_cons.mp hp with rfl | hp
    · exact hH_5
    · exact hL (hW_4 p hp)
  have hM_5 : M ∈ V5 := V5.add_mem hT_5 (rLin_mem_space V5 _ _ hV_5)
  have hF_5 : F ∈ V5 := rLin_mem_space V5 _ _ hV_5
  have hG_5 : G ∈ V5 := rLin_mem_space V5 _ _ hV_5
  have hL_5 : L ∈ V5 := V5.add_mem hH_5 (rLin_mem_space V5 _ _ (fun p hp => hV_5 p (List.mem_cons_of_mem H hp)))
  -- Gate 6: U1 = (M + L + F + G) * (M + L - F - G)
  have hU1a : M + L + F + G ∈ V5 := V5.add_mem (V5.add_mem (V5.add_mem hM_5 hL_5) hF_5) hG_5
  have hU1b : M + L - F - G ∈ V5 := V5.sub_mem (V5.sub_mem (V5.add_mem hM_5 hL_5) hF_5) hG_5
  refine Computes.gate hU1a hU1b ?_
  let V6 : Space ℝ := V5 ⊔ Submodule.span ℝ {U1}
  have hX0_6 : X0 ∈ V6 := hL hX0_5
  have hX1_6 : X1 ∈ V6 := hL hX1_5
  have hX2_6 : X2 ∈ V6 := hL hX2_5
  have hQ_6 : Q ∈ V6 := hL hQ_5
  have hR_6 : R ∈ V6 := hL hR_5
  have hH_6 : H ∈ V6 := hL hH_5
  have hT_6 : T ∈ V6 := hL hT_5
  have hM_6 : M ∈ V6 := hL hM_5
  have hF_6 : F ∈ V6 := hL hF_5
  have hG_6 : G ∈ V6 := hL hG_5
  have hL_6 : L ∈ V6 := hL hL_5
  have hU1_6 : U1 ∈ V6 := hR
  -- Gate 7: U2 = (M - L + F - G) * (M - L - F + G)
  have hU2a : M - L + F - G ∈ V6 := V6.sub_mem (V6.add_mem (V6.sub_mem hM_6 hL_6) hF_6) hG_6
  have hU2b : M - L - F + G ∈ V6 := V6.add_mem (V6.sub_mem (V6.sub_mem hM_6 hL_6) hF_6) hG_6
  refine Computes.gate hU2a hU2b ?_
  let V7 : Space ℝ := V6 ⊔ Submodule.span ℝ {U2}
  have hX0_7 : X0 ∈ V7 := hL hX0_6
  have hX1_7 : X1 ∈ V7 := hL hX1_6
  have hX2_7 : X2 ∈ V7 := hL hX2_6
  have hQ_7 : Q ∈ V7 := hL hQ_6
  have hR_7 : R ∈ V7 := hL hR_6
  have hH_7 : H ∈ V7 := hL hH_6
  have hT_7 : T ∈ V7 := hL hT_6
  have hU1_7 : U1 ∈ V7 := hL hU1_6
  have hU2_7 : U2 ∈ V7 := hR
  have hP_eq : P = (1 / 2 : ℝ) • U1 + (1 / 2 : ℝ) • U2 := by
    have h2 : C (2 : ℝ) * P = U1 + U2 := by
      rw [map_ofNat]; dsimp only [P, U1, U2]; ring
    have hc2 : C (1 / 2 : ℝ) * C (2 : ℝ) = (1 : ℝ[X]) := by rw [← map_mul]; norm_num
    rw [show (1 / 2 : ℝ) • U1 = C (1 / 2 : ℝ) * U1 by rw [Algebra.smul_def]; rfl,
        show (1 / 2 : ℝ) • U2 = C (1 / 2 : ℝ) * U2 by rw [Algebra.smul_def]; rfl,
        ← mul_add, ← h2, ← mul_assoc, hc2, one_mul]
  have hD_eq : D = (1 / 4 : ℝ) • U1 - (1 / 4 : ℝ) • U2 := by
    have h4 : C (4 : ℝ) * D = U1 - U2 := by
      rw [map_ofNat]; dsimp only [D, U1, U2]; ring
    have hc4 : C (1 / 4 : ℝ) * C (4 : ℝ) = (1 : ℝ[X]) := by rw [← map_mul]; norm_num
    rw [show (1 / 4 : ℝ) • U1 = C (1 / 4 : ℝ) * U1 by rw [Algebra.smul_def]; rfl,
        show (1 / 4 : ℝ) • U2 = C (1 / 4 : ℝ) * U2 by rw [Algebra.smul_def]; rfl,
        ← mul_sub, ← h4, ← mul_assoc, hc4, one_mul]
  have hP_7 : P ∈ V7 := by rw [hP_eq]; exact V7.add_mem (V7.smul_mem _ hU1_7) (V7.smul_mem _ hU2_7)
  have hD_7 : D ∈ V7 := by rw [hD_eq]; exact V7.sub_mem (V7.smul_mem _ hU1_7) (V7.smul_mem _ hU2_7)
  -- Gate 8: last
  have hB33_7 : ∀ p ∈ ([D, T, H, R, Q, X2, X1] : List ℝ[X]), p ∈ V7 := by
    intro p hp; rcases List.mem_cons.mp hp with rfl | hp
    · exact hD_7
    · rcases List.mem_cons.mp hp with rfl | hp
      · exact hT_7
      · rcases List.mem_cons.mp hp with rfl | hp
        · exact hH_7
        · rcases List.mem_cons.mp hp with rfl | hp
          · exact hR_7
          · rcases List.mem_cons.mp hp with rfl | hp
            · exact hQ_7
            · rcases List.mem_cons.mp hp with rfl | hp
              · exact hX2_7
              · rcases List.mem_cons.mp hp with rfl | hp
                · exact hX1_7
                · cases hp
  have hLA_7 : P + rLin [z ⟨33, by omega⟩, z ⟨34, by omega⟩, z ⟨35, by omega⟩, z ⟨36, by omega⟩,
      z ⟨37, by omega⟩, z ⟨38, by omega⟩, z ⟨39, by omega⟩] [D, T, H, R, Q, X2, X1] ∈ V7 :=
    V7.add_mem hP_7 (rLin_mem_space V7 _ _ hB33_7)
  have hLB_7 : D + rLin [z ⟨40, by omega⟩, z ⟨41, by omega⟩, z ⟨42, by omega⟩, z ⟨43, by omega⟩,
      z ⟨44, by omega⟩, z ⟨45, by omega⟩] [T, H, R, Q, X2, X1] ∈ V7 :=
    V7.add_mem hD_7 (rLin_mem_space V7 _ _ (fun p hp => hB33_7 p (List.mem_cons_of_mem D hp)))
  refine Computes.gate hLA_7 hLB_7 ?_
  let V8 : Space ℝ := V7 ⊔ Submodule.span ℝ {last}
  refine Computes.finish ?_
  refine V8.add_mem hR (rLin_mem_space V8 _ _ ?_)
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp
  · exact hL hP_7
  · rcases List.mem_cons.mp hp with rfl | hp
    · exact hL hD_7
    · rcases List.mem_cons.mp hp with rfl | hp
      · exact hL hT_7
      · rcases List.mem_cons.mp hp with rfl | hp
        · exact hL hH_7
        · rcases List.mem_cons.mp hp with rfl | hp
          · exact hL hR_7
          · rcases List.mem_cons.mp hp with rfl | hp
            · exact hL hQ_7
            · rcases List.mem_cons.mp hp with rfl | hp
              · exact hL hX2_7
              · rcases List.mem_cons.mp hp with rfl | hp
                · exact hL hX1_7
                · rcases List.mem_cons.mp hp with rfl | hp
                  · exact hL hX0_7
                  · cases hp

/-! ### 4. Real-Analyticity of `eight55Map` -/

lemma analyticAt_coord55 (i : Fin 55) (z : VecN 55) : AnalyticAt ℝ (fun w : VecN 55 => w i) z :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 55 => ℝ) i).analyticAt z

lemma eight55Poly_analyticAt (z : VecN 55) : PolyAnalyticAt 55 eight55Poly z := by
  have hc : ∀ i : Fin 55, AnalyticAt ℝ (fun w : VecN 55 => w i) z := fun i => analyticAt_coord55 i z
  have hX0 : PolyAnalyticAt 55 (fun _ => (X : ℝ[X]) ^ 0) z := polyAnalyticAt_const _ z
  have hX1 : PolyAnalyticAt 55 (fun _ => (X : ℝ[X]) ^ 1) z := polyAnalyticAt_const _ z
  have hX2 : PolyAnalyticAt 55 (fun _ => (X : ℝ[X]) ^ 2) z := polyAnalyticAt_const _ z
  have hQ : PolyAnalyticAt 55 (fun w => (evalReal55Part1 w).Q) z :=
    polyAnalyticAt_mul hX2 (polyAnalyticAt_add hX2 (polyAnalyticAt_C_mul (hc ⟨0, by omega⟩) hX1))
  have hR : PolyAnalyticAt 55 (fun w => (evalReal55Part1 w).R) z :=
    polyAnalyticAt_sub
      (polyAnalyticAt_mul hX1
        (polyAnalyticAt_add hQ
          (polyAnalyticAt_C_mul ((hc ⟨1, by omega⟩).add ((hc ⟨0, by omega⟩).mul (hc ⟨0, by omega⟩))) hX2)))
      (polyAnalyticAt_C_mul (hc ⟨0, by omega⟩) hQ)
  have hH0 : PolyAnalyticAt 55 (fun w => (evalReal55Part1 w).H0) z :=
    polyAnalyticAt_mul
      (polyAnalyticAt_add
        (polyAnalyticAt_add hR (polyAnalyticAt_C_mul (hc ⟨2, by omega⟩) hQ))
        (polyAnalyticAt_C_mul (hc ⟨5, by omega⟩) hX1))
      (polyAnalyticAt_add
        (polyAnalyticAt_add
          (polyAnalyticAt_add hR (polyAnalyticAt_C_mul (hc ⟨3, by omega⟩) hQ))
          (polyAnalyticAt_C_mul (hc ⟨4, by omega⟩) hX2))
        (polyAnalyticAt_C_mul (hc ⟨6, by omega⟩) hX1))
  have hH1 : PolyAnalyticAt 55 (fun w => (evalReal55Part1 w).H1) z := polyAnalyticAt_rSubCoeff 5 hH0 hR
  have hH2 : PolyAnalyticAt 55 (fun w => (evalReal55Part1 w).H2) z := polyAnalyticAt_rSubCoeff 4 hH1 hQ
  have hH : PolyAnalyticAt 55 (fun w => (evalReal55Part1 w).H) z := polyAnalyticAt_rSubCoeff 2 hH2 hX2
  have hT : PolyAnalyticAt 55 (fun w => (evalReal55Part1 w).T) z :=
    polyAnalyticAt_mul
      (polyAnalyticAt_add hH (polyAnalyticAt_rLin
        [fun w => w ⟨7, by omega⟩, fun w => w ⟨8, by omega⟩, fun w => w ⟨9, by omega⟩, fun w => w ⟨10, by omega⟩]
        [fun w => (evalReal55Part1 w).R, fun w => (evalReal55Part1 w).Q, fun _ => X ^ 2, fun _ => X ^ 1]
        (by intro f hf; rcases List.mem_cons.mp hf with rfl | hf <;> [exact hc _; rcases List.mem_cons.mp hf with rfl | hf <;> [exact hc _; rcases List.mem_cons.mp hf with rfl | hf <;> [exact hc _; rcases List.mem_cons.mp hf with rfl | hf <;> [exact hc _; cases hf]]]])
        (by intro P hP; rcases List.mem_cons.mp hP with rfl | hP <;> [exact hR; rcases List.mem_cons.mp hP with rfl | hP <;> [exact hQ; rcases List.mem_cons.mp hP with rfl | hP <;> [exact hX2; rcases List.mem_cons.mp hP with rfl | hP <;> [exact hX1; cases hP]]]])))
      (polyAnalyticAt_add hR (polyAnalyticAt_rLin
        [fun w => w ⟨11, by omega⟩, fun w => w ⟨12, by omega⟩, fun w => w ⟨13, by omega⟩]
        [fun w => (evalReal55Part1 w).Q, fun _ => X ^ 2, fun _ => X ^ 1]
        (by intro f hf; rcases List.mem_cons.mp hf with rfl | hf <;> [exact hc _; rcases List.mem_cons.mp hf with rfl | hf <;> [exact hc _; rcases List.mem_cons.mp hf with rfl | hf <;> [exact hc _; cases hf]]])
        (by intro P hP; rcases List.mem_cons.mp hP with rfl | hP <;> [exact hQ; rcases List.mem_cons.mp hP with rfl | hP <;> [exact hX2; rcases List.mem_cons.mp hP with rfl | hP <;> [exact hX1; cases hP]]])))
  have hV : ∀ P ∈ ([fun w => (evalReal55Part1 w).H, fun w => (evalReal55Part1 w).R,
      fun w => (evalReal55Part1 w).Q, fun _ => (X : ℝ[X]) ^ 2, fun _ => (X : ℝ[X]) ^ 1] :
      List (VecN 55 → ℝ[X])), PolyAnalyticAt 55 P z := by
    intro P hP; rcases List.mem_cons.mp hP with rfl | hP
    · exact hH
    · rcases List.mem_cons.mp hP with rfl | hP
      · exact hR
      · rcases List.mem_cons.mp hP with rfl | hP
        · exact hQ
        · rcases List.mem_cons.mp hP with rfl | hP
          · exact hX2
          · rcases List.mem_cons.mp hP with rfl | hP
            · exact hX1
            · cases hP
  have hM : PolyAnalyticAt 55 (fun w => (evalReal55Part1 w).M) z :=
    polyAnalyticAt_add hT (polyAnalyticAt_rLin
      [fun w => w ⟨14, by omega⟩, fun w => w ⟨15, by omega⟩, fun w => w ⟨16, by omega⟩, fun w => w ⟨17, by omega⟩, fun w => w ⟨18, by omega⟩]
      [fun w => (evalReal55Part1 w).H, fun w => (evalReal55Part1 w).R, fun w => (evalReal55Part1 w).Q, fun _ => X ^ 2, fun _ => X ^ 1]
      (by intro f hf; rcases List.mem_cons.mp hf with rfl | hf <;> [exact hc _; rcases List.mem_cons.mp hf with rfl | hf <;> [exact hc _; rcases List.mem_cons.mp hf with rfl | hf <;> [exact hc _; rcases List.mem_cons.mp hf with rfl | hf <;> [exact hc _; rcases List.mem_cons.mp hf with rfl | hf <;> [exact hc _; cases hf]]]]])
      hV)
  have hF : PolyAnalyticAt 55 (fun w => (evalReal55Part1 w).F) z :=
    polyAnalyticAt_rLin
      [fun w => w ⟨19, by omega⟩, fun w => w ⟨20, by omega⟩, fun w => w ⟨21, by omega⟩, fun w => w ⟨22, by omega⟩, fun w => w ⟨23, by omega⟩]
      [fun w => (evalReal55Part1 w).H, fun w => (evalReal55Part1 w).R, fun w => (evalReal55Part1 w).Q, fun _ => X ^ 2, fun _ => X ^ 1]
      (by intro f hf; rcases List.mem_cons.mp hf with rfl | hf <;> [exact hc _; rcases List.mem_cons.mp hf with rfl | hf <;> [exact hc _; rcases List.mem_cons.mp hf with rfl | hf <;> [exact hc _; rcases List.mem_cons.mp hf with rfl | hf <;> [exact hc _; rcases List.mem_cons.mp hf with rfl | hf <;> [exact hc _; cases hf]]]]])
      hV
  have hG : PolyAnalyticAt 55 (fun w => (evalReal55Part1 w).G) z :=
    polyAnalyticAt_rLin
      [fun w => w ⟨24, by omega⟩, fun w => w ⟨25, by omega⟩, fun w => w ⟨26, by omega⟩, fun w => w ⟨27, by omega⟩, fun w => w ⟨28, by omega⟩]
      [fun w => (evalReal55Part1 w).H, fun w => (evalReal55Part1 w).R, fun w => (evalReal55Part1 w).Q, fun _ => X ^ 2, fun _ => X ^ 1]
      (by intro f hf; rcases List.mem_cons.mp hf with rfl | hf <;> [exact hc _; rcases List.mem_cons.mp hf with rfl | hf <;> [exact hc _; rcases List.mem_cons.mp hf with rfl | hf <;> [exact hc _; rcases List.mem_cons.mp hf with rfl | hf <;> [exact hc _; rcases List.mem_cons.mp hf with rfl | hf <;> [exact hc _; cases hf]]]]])
      hV
  have hL : PolyAnalyticAt 55 (fun w => (evalReal55Part1 w).L) z :=
    polyAnalyticAt_add hH (polyAnalyticAt_rLin
      [fun w => w ⟨29, by omega⟩, fun w => w ⟨30, by omega⟩, fun w => w ⟨31, by omega⟩, fun w => w ⟨32, by omega⟩]
      [fun w => (evalReal55Part1 w).R, fun w => (evalReal55Part1 w).Q, fun _ => X ^ 2, fun _ => X ^ 1]
      (by intro f hf; rcases List.mem_cons.mp hf with rfl | hf <;> [exact hc _; rcases List.mem_cons.mp hf with rfl | hf <;> [exact hc _; rcases List.mem_cons.mp hf with rfl | hf <;> [exact hc _; rcases List.mem_cons.mp hf with rfl | hf <;> [exact hc _; cases hf]]]])
      (fun P hP => hV P (List.mem_cons_of_mem _ hP)))
  have hP : PolyAnalyticAt 55 (fun w => (evalReal55Part2 w (evalReal55Part1 w)).P) z :=
    polyAnalyticAt_sub
      (polyAnalyticAt_sub (polyAnalyticAt_add (polyAnalyticAt_mul hM hM) (polyAnalyticAt_mul hL hL))
        (polyAnalyticAt_mul hF hF))
      (polyAnalyticAt_mul hG hG)
  have hD : PolyAnalyticAt 55 (fun w => (evalReal55Part2 w (evalReal55Part1 w)).D) z :=
    polyAnalyticAt_sub (polyAnalyticAt_mul hM hL) (polyAnalyticAt_mul hF hG)
  have hB33 : ∀ P ∈ ([fun w => (evalReal55Part2 w (evalReal55Part1 w)).D,
      fun w => (evalReal55Part1 w).T, fun w => (evalReal55Part1 w).H,
      fun w => (evalReal55Part1 w).R, fun w => (evalReal55Part1 w).Q,
      fun _ => (X : ℝ[X]) ^ 2, fun _ => (X : ℝ[X]) ^ 1] : List (VecN 55 → ℝ[X])),
      PolyAnalyticAt 55 P z := by
    intro P hP'; rcases List.mem_cons.mp hP' with rfl | hP'
    · exact hD
    · rcases List.mem_cons.mp hP' with rfl | hP'
      · exact hT
      · exact hV P hP'
  have hlast : PolyAnalyticAt 55 (fun w => (evalReal55Part2 w (evalReal55Part1 w)).last) z :=
    polyAnalyticAt_mul
      (polyAnalyticAt_add hP (polyAnalyticAt_rLin
        [fun w => w ⟨33, by omega⟩, fun w => w ⟨34, by omega⟩, fun w => w ⟨35, by omega⟩, fun w => w ⟨36, by omega⟩,
         fun w => w ⟨37, by omega⟩, fun w => w ⟨38, by omega⟩, fun w => w ⟨39, by omega⟩]
        [fun w => (evalReal55Part2 w (evalReal55Part1 w)).D, fun w => (evalReal55Part1 w).T,
         fun w => (evalReal55Part1 w).H, fun w => (evalReal55Part1 w).R, fun w => (evalReal55Part1 w).Q,
         fun _ => X ^ 2, fun _ => X ^ 1]
        (by intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf; rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hc _)
        hB33))
      (polyAnalyticAt_add hD (polyAnalyticAt_rLin
        [fun w => w ⟨40, by omega⟩, fun w => w ⟨41, by omega⟩, fun w => w ⟨42, by omega⟩,
         fun w => w ⟨43, by omega⟩, fun w => w ⟨44, by omega⟩, fun w => w ⟨45, by omega⟩]
        [fun w => (evalReal55Part1 w).T, fun w => (evalReal55Part1 w).H, fun w => (evalReal55Part1 w).R,
         fun w => (evalReal55Part1 w).Q, fun _ => X ^ 2, fun _ => X ^ 1]
        (by intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf; rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> exact hc _)
        (fun P hP' => hB33 P (List.mem_cons_of_mem _ hP'))))
  refine polyAnalyticAt_add hlast (polyAnalyticAt_rLin
    [fun w => w ⟨46, by omega⟩, fun w => w ⟨47, by omega⟩, fun w => w ⟨48, by omega⟩, fun w => w ⟨49, by omega⟩,
     fun w => w ⟨50, by omega⟩, fun w => w ⟨51, by omega⟩, fun w => w ⟨52, by omega⟩, fun w => w ⟨53, by omega⟩,
     fun w => w ⟨54, by omega⟩]
    [fun w => (evalReal55Part2 w (evalReal55Part1 w)).P, fun w => (evalReal55Part2 w (evalReal55Part1 w)).D,
     fun w => (evalReal55Part1 w).T, fun w => (evalReal55Part1 w).H, fun w => (evalReal55Part1 w).R,
     fun w => (evalReal55Part1 w).Q, fun _ => X ^ 2, fun _ => X ^ 1, fun _ => X ^ 0]
    (by intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf; rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hc _) ?_)
  intro P hP'
  rcases List.mem_cons.mp hP' with rfl | hP'
  · exact hP
  · rcases List.mem_cons.mp hP' with rfl | hP'
    · exact hD
    · rcases List.mem_cons.mp hP' with rfl | hP'
      · exact hT
      · rcases List.mem_cons.mp hP' with rfl | hP'
        · exact hH
        · rcases List.mem_cons.mp hP' with rfl | hP'
          · exact hR
          · rcases List.mem_cons.mp hP' with rfl | hP'
            · exact hQ
            · rcases List.mem_cons.mp hP' with rfl | hP'
              · exact hX2
              · rcases List.mem_cons.mp hP' with rfl | hP'
                · exact hX1
                · rcases List.mem_cons.mp hP' with rfl | hP'
                  · exact hX0
                  · cases hP'

theorem eight55Map_analyticAt (z : VecN 55) : AnalyticAt ℝ eight55Map z := by
  have h := eight55Poly_analyticAt z
  have heq : eight55Map = fun w => ∑ i : Fin 55, (eight55Map w i) • (Pi.single i (1 : ℝ) : VecN 55) := by
    funext w; ext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [heq]
  exact Finset.analyticAt_fun_sum Finset.univ fun i _ =>
    (h i.val).smul analyticAt_const

/-! ### 5. Computable `B224` Forward & Jacobian Evaluators and Soundness -/

def makeCenterBalls55 (rad : Int) : List B224 :=
  center55.map (fun m => ⟨m, rad⟩)

def zGet (zs : List B224) (i : ℕ) : B224 := pGet zs i

structure BallPart1_55 where
  Q : List B224
  R : List B224
  H0 : List B224
  H1 : List B224
  H2 : List B224
  H : List B224
  T : List B224
  M : List B224
  F : List B224
  G : List B224
  L : List B224
  deriving DecidableEq

structure BallPart2_55 where
  P : List B224
  D : List B224
  last : List B224
  out : List B224
  deriving DecidableEq

def evalBall55Part1 (zs : List B224) : BallPart1_55 :=
  let t := zGet zs 0
  let a := zGet zs 1
  let c := zGet zs 2
  let d := zGet zs 3
  let b := zGet zs 4
  let u := zGet zs 5
  let v := zGet zs 6
  let X1 := pPower 1
  let X2 := pPower 2
  let Q := pMul X2 (pAdd X2 (pScale t X1))
  let R := pSub (pMul X1 (pAdd Q (pScale (bAdd a (bMul t t)) X2))) (pScale t Q)
  let H0 := pMul (pAdd (pAdd R (pScale c Q)) (pScale u X1))
                 (pAdd (pAdd (pAdd R (pScale d Q)) (pScale b X2)) (pScale v X1))
  let H1 := bSubCoeff H0 R 5
  let H2 := bSubCoeff H1 Q 4
  let H := bSubCoeff H2 X2 2
  let W := [R, Q, X2, X1]
  let V := [H, R, Q, X2, X1]
  let z7_11 := [zGet zs 7, zGet zs 8, zGet zs 9, zGet zs 10]
  let z11_14 := [zGet zs 11, zGet zs 12, zGet zs 13]
  let z14_19 := [zGet zs 14, zGet zs 15, zGet zs 16, zGet zs 17, zGet zs 18]
  let z19_24 := [zGet zs 19, zGet zs 20, zGet zs 21, zGet zs 22, zGet zs 23]
  let z24_29 := [zGet zs 24, zGet zs 25, zGet zs 26, zGet zs 27, zGet zs 28]
  let z29_33 := [zGet zs 29, zGet zs 30, zGet zs 31, zGet zs 32]
  let T := pMul (pAdd H (bLin z7_11 W)) (pAdd R (bLin z11_14 [Q, X2, X1]))
  let M := pAdd T (bLin z14_19 V)
  let F := bLin z19_24 V
  let G := bLin z24_29 V
  let L := pAdd H (bLin z29_33 W)
  ⟨Q, R, H0, H1, H2, H, T, M, F, G, L⟩

def evalBall55Part2 (zs : List B224) (p1 : BallPart1_55) : BallPart2_55 :=
  let one := pPower 0
  let X1 := pPower 1
  let X2 := pPower 2
  let P := pSub (pSub (pAdd (pMul p1.M p1.M) (pMul p1.L p1.L)) (pMul p1.F p1.F)) (pMul p1.G p1.G)
  let D := pSub (pMul p1.M p1.L) (pMul p1.F p1.G)
  let z33_40 := [zGet zs 33, zGet zs 34, zGet zs 35, zGet zs 36, zGet zs 37, zGet zs 38, zGet zs 39]
  let z40_46 := [zGet zs 40, zGet zs 41, zGet zs 42, zGet zs 43, zGet zs 44, zGet zs 45]
  let z46_55 := [zGet zs 46, zGet zs 47, zGet zs 48, zGet zs 49, zGet zs 50, zGet zs 51,
                 zGet zs 52, zGet zs 53, zGet zs 54]
  let last := pMul (pAdd P (bLin z33_40 [D, p1.T, p1.H, p1.R, p1.Q, X2, X1]))
                   (pAdd D (bLin z40_46 [p1.T, p1.H, p1.R, p1.Q, X2, X1]))
  let out := pAdd last (bLin z46_55 [P, D, p1.T, p1.H, p1.R, p1.Q, X2, X1, one])
  ⟨P, D, last, out⟩

def evalEight55Ball (zs : List B224) : List B224 :=
  (evalBall55Part2 zs (evalBall55Part1 zs)).out

def evalCenterRes55 : List B224 :=
  (List.range 55).map (fun j => pGet (evalEight55Ball (makeCenterBalls55 0)) j)

def dCoordB (k i : ℕ) : B224 := if i == k then bOne else bZero

def evalEight55JacColFrom (zs : List B224) (p1 : BallPart1_55) (p2 : BallPart2_55) (k : ℕ) : List B224 :=
  let t := zGet zs 0
  let c := zGet zs 2
  let d := zGet zs 3
  let b := zGet zs 4
  let u := zGet zs 5
  let v := zGet zs 6
  let dt := dCoordB k 0
  let da := dCoordB k 1
  let dc := dCoordB k 2
  let dd := dCoordB k 3
  let db := dCoordB k 4
  let du := dCoordB k 5
  let dv := dCoordB k 6
  let one := pPower 0
  let X1 := pPower 1
  let X2 := pPower 2
  let dQ := pMul X2 (pScale dt X1)
  let d_att := bAdd da (bAdd (bMul dt t) (bMul t dt))
  let dR := pSub (pMul X1 (pAdd dQ (pScale d_att X2))) (pAdd (pScale dt p1.Q) (pScale t dQ))
  let A_H := pAdd (pAdd p1.R (pScale c p1.Q)) (pScale u X1)
  let B_H := pAdd (pAdd (pAdd p1.R (pScale d p1.Q)) (pScale b X2)) (pScale v X1)
  let dA_H := pAdd (pAdd dR (pAdd (pScale dc p1.Q) (pScale c dQ))) (pScale du X1)
  let dB_H := pAdd (pAdd (pAdd dR (pAdd (pScale dd p1.Q) (pScale d dQ))) (pScale db X2)) (pScale dv X1)
  let dH0 := pAdd (pMul dA_H B_H) (pMul A_H dB_H)
  let dH1 := pSub dH0 (pAdd (pScale (pGet dH0 5) p1.R) (pScale (pGet p1.H0 5) dR))
  let dH2 := pSub dH1 (pAdd (pScale (pGet dH1 4) p1.Q) (pScale (pGet p1.H1 4) dQ))
  let dH := pSub dH2 (pScale (pGet dH2 2) X2)
  let W := [p1.R, p1.Q, X2, X1]
  let dW := [dR, dQ, [], []]
  let V := [p1.H, p1.R, p1.Q, X2, X1]
  let dV := [dH, dR, dQ, [], []]
  let z7_11 := [zGet zs 7, zGet zs 8, zGet zs 9, zGet zs 10]
  let dz7_11 := [dCoordB k 7, dCoordB k 8, dCoordB k 9, dCoordB k 10]
  let z11_14 := [zGet zs 11, zGet zs 12, zGet zs 13]
  let dz11_14 := [dCoordB k 11, dCoordB k 12, dCoordB k 13]
  let A_T := pAdd p1.H (bLin z7_11 W)
  let B_T := pAdd p1.R (bLin z11_14 [p1.Q, X2, X1])
  let dA_T := pAdd dH (dbLin z7_11 dz7_11 W dW)
  let dB_T := pAdd dR (dbLin z11_14 dz11_14 [p1.Q, X2, X1] [dQ, [], []])
  let dT := pAdd (pMul dA_T B_T) (pMul A_T dB_T)
  let z14_19 := [zGet zs 14, zGet zs 15, zGet zs 16, zGet zs 17, zGet zs 18]
  let dz14_19 := [dCoordB k 14, dCoordB k 15, dCoordB k 16, dCoordB k 17, dCoordB k 18]
  let z19_24 := [zGet zs 19, zGet zs 20, zGet zs 21, zGet zs 22, zGet zs 23]
  let dz19_24 := [dCoordB k 19, dCoordB k 20, dCoordB k 21, dCoordB k 22, dCoordB k 23]
  let z24_29 := [zGet zs 24, zGet zs 25, zGet zs 26, zGet zs 27, zGet zs 28]
  let dz24_29 := [dCoordB k 24, dCoordB k 25, dCoordB k 26, dCoordB k 27, dCoordB k 28]
  let z29_33 := [zGet zs 29, zGet zs 30, zGet zs 31, zGet zs 32]
  let dz29_33 := [dCoordB k 29, dCoordB k 30, dCoordB k 31, dCoordB k 32]
  let dM := pAdd dT (dbLin z14_19 dz14_19 V dV)
  let dF := dbLin z19_24 dz19_24 V dV
  let dG := dbLin z24_29 dz24_29 V dV
  let dL := pAdd dH (dbLin z29_33 dz29_33 W dW)
  let dP := pSub (pSub (pAdd (pAdd (pMul dM p1.M) (pMul p1.M dM)) (pAdd (pMul dL p1.L) (pMul p1.L dL)))
                       (pAdd (pMul dF p1.F) (pMul p1.F dF)))
                 (pAdd (pMul dG p1.G) (pMul p1.G dG))
  let dD := pSub (pAdd (pMul dM p1.L) (pMul p1.M dL)) (pAdd (pMul dF p1.G) (pMul p1.F dG))
  let z33_40 := [zGet zs 33, zGet zs 34, zGet zs 35, zGet zs 36, zGet zs 37, zGet zs 38, zGet zs 39]
  let dz33_40 := [dCoordB k 33, dCoordB k 34, dCoordB k 35, dCoordB k 36, dCoordB k 37, dCoordB k 38, dCoordB k 39]
  let z40_46 := [zGet zs 40, zGet zs 41, zGet zs 42, zGet zs 43, zGet zs 44, zGet zs 45]
  let dz40_46 := [dCoordB k 40, dCoordB k 41, dCoordB k 42, dCoordB k 43, dCoordB k 44, dCoordB k 45]
  let z46_55 := [zGet zs 46, zGet zs 47, zGet zs 48, zGet zs 49, zGet zs 50, zGet zs 51,
                 zGet zs 52, zGet zs 53, zGet zs 54]
  let dz46_55 := [dCoordB k 46, dCoordB k 47, dCoordB k 48, dCoordB k 49, dCoordB k 50, dCoordB k 51,
                  dCoordB k 52, dCoordB k 53, dCoordB k 54]
  let A_last := pAdd p2.P (bLin z33_40 [p2.D, p1.T, p1.H, p1.R, p1.Q, X2, X1])
  let B_last := pAdd p2.D (bLin z40_46 [p1.T, p1.H, p1.R, p1.Q, X2, X1])
  let dA_last := pAdd dP (dbLin z33_40 dz33_40 [p2.D, p1.T, p1.H, p1.R, p1.Q, X2, X1]
                                               [dD, dT, dH, dR, dQ, [], []])
  let dB_last := pAdd dD (dbLin z40_46 dz40_46 [p1.T, p1.H, p1.R, p1.Q, X2, X1]
                                               [dT, dH, dR, dQ, [], []])
  let dlast := pAdd (pMul dA_last B_last) (pMul A_last dB_last)
  let dout := pAdd dlast (dbLin z46_55 dz46_55 [p2.P, p2.D, p1.T, p1.H, p1.R, p1.Q, X2, X1, one]
                                               [dP, dD, dT, dH, dR, dQ, [], [], []])
  (List.range 55).map (fun j => pGet dout j)

def evalBoxJacCol55 (k : ℕ) : List B224 :=
  let zs := makeCenterBalls55 boxRad55
  let p1 := evalBall55Part1 zs
  let p2 := evalBall55Part2 zs p1
  evalEight55JacColFrom zs p1 p2 k

/-! ### 6. Soundness of `evalEight55Ball` and `evalEight55JacColFrom` -/

lemma makeCenterBalls55_mem (z : VecN 55) (rad : Int)
    (hz : ∀ i : Fin 55, |z i - z0_55 i| ≤ (rad : ℝ) / U224R) (i : Fin 55) :
    (zGet (makeCenterBalls55 rad) i.val).Mem (z i) := by
  unfold zGet makeCenterBalls55
  have hget : pGet (center55.map (fun m => (⟨m, rad⟩ : B224))) i.val = ⟨listGetInt center55 i.val, rad⟩ := by
    have hi : i.val < center55.length := by rw [center55_length]; exact i.isLt
    have h1 : ∀ (l : List Int) (k : ℕ), k < l.length →
        pGet (l.map (fun m => (⟨m, rad⟩ : B224))) k = ⟨listGetInt l k, rad⟩ := by
      intro l
      induction l with
      | nil => intro k hk; cases hk
      | cons x xs ih =>
        intro k hk
        cases k with
        | zero => rfl
        | succ k' => exact ih k' (Nat.lt_of_succ_lt_succ hk)
    exact h1 center55 i.val hi
  rw [hget]
  simpa [B224.Mem, z0_55] using hz i

structure Part1Mem55 (r : RealPart1_55) (b : BallPart1_55) : Prop where
  Q : PolyMem r.Q b.Q
  R : PolyMem r.R b.R
  H0 : PolyMem r.H0 b.H0
  H1 : PolyMem r.H1 b.H1
  H2 : PolyMem r.H2 b.H2
  H : PolyMem r.H b.H
  T : PolyMem r.T b.T
  M : PolyMem r.M b.M
  F : PolyMem r.F b.F
  G : PolyMem r.G b.G
  L : PolyMem r.L b.L

structure Part2Mem55 (r : RealPart2_55) (b : BallPart2_55) : Prop where
  P : PolyMem r.P b.P
  D : PolyMem r.D b.D
  last : PolyMem r.last b.last
  out : PolyMem r.out b.out

lemma evalBall55Part1_sound (z : VecN 55) (zs : List B224)
    (hz : ∀ i : Fin 55, (zGet zs i.val).Mem (z i)) :
    Part1Mem55 (evalReal55Part1 z) (evalBall55Part1 zs) := by
  have hX1 : PolyMem ((X : ℝ[X]) ^ 1) (pPower 1) := polyMem_power 1
  have hX2 : PolyMem ((X : ℝ[X]) ^ 2) (pPower 2) := polyMem_power 2
  have hQ : PolyMem (evalReal55Part1 z).Q (evalBall55Part1 zs).Q :=
    polyMem_mul hX2 (polyMem_add hX2 (polyMem_scale (hz ⟨0, by omega⟩) hX1))
  have hR : PolyMem (evalReal55Part1 z).R (evalBall55Part1 zs).R :=
    polyMem_sub
      (polyMem_mul hX1 (polyMem_add hQ (polyMem_scale (bAdd_mem (hz ⟨1, by omega⟩) (bMul_mem (hz ⟨0, by omega⟩) (hz ⟨0, by omega⟩))) hX2)))
      (polyMem_scale (hz ⟨0, by omega⟩) hQ)
  have hH0 : PolyMem (evalReal55Part1 z).H0 (evalBall55Part1 zs).H0 :=
    polyMem_mul
      (polyMem_add (polyMem_add hR (polyMem_scale (hz ⟨2, by omega⟩) hQ)) (polyMem_scale (hz ⟨5, by omega⟩) hX1))
      (polyMem_add (polyMem_add (polyMem_add hR (polyMem_scale (hz ⟨3, by omega⟩) hQ)) (polyMem_scale (hz ⟨4, by omega⟩) hX2)) (polyMem_scale (hz ⟨6, by omega⟩) hX1))
  have hH1 : PolyMem (evalReal55Part1 z).H1 (evalBall55Part1 zs).H1 := polyMem_bSubCoeff 5 hH0 hR
  have hH2 : PolyMem (evalReal55Part1 z).H2 (evalBall55Part1 zs).H2 := polyMem_bSubCoeff 4 hH1 hQ
  have hH : PolyMem (evalReal55Part1 z).H (evalBall55Part1 zs).H := polyMem_bSubCoeff 2 hH2 hX2
  have hW : List.Forall₂ PolyMem [(evalReal55Part1 z).R, (evalReal55Part1 z).Q, X ^ 2, X ^ 1]
      [(evalBall55Part1 zs).R, (evalBall55Part1 zs).Q, pPower 2, pPower 1] :=
    List.Forall₂.cons hR (List.Forall₂.cons hQ (List.Forall₂.cons hX2 (List.Forall₂.cons hX1 List.Forall₂.nil)))
  have hW1 : List.Forall₂ PolyMem [(evalReal55Part1 z).Q, X ^ 2, X ^ 1]
      [(evalBall55Part1 zs).Q, pPower 2, pPower 1] :=
    List.Forall₂.cons hQ (List.Forall₂.cons hX2 (List.Forall₂.cons hX1 List.Forall₂.nil))
  have hV : List.Forall₂ PolyMem [(evalReal55Part1 z).H, (evalReal55Part1 z).R, (evalReal55Part1 z).Q, X ^ 2, X ^ 1]
      [(evalBall55Part1 zs).H, (evalBall55Part1 zs).R, (evalBall55Part1 zs).Q, pPower 2, pPower 1] :=
    List.Forall₂.cons hH hW
  have hT : PolyMem (evalReal55Part1 z).T (evalBall55Part1 zs).T :=
    polyMem_mul
      (polyMem_add hH (polyMem_bLin
        (List.Forall₂.cons (hz ⟨7, by omega⟩) (List.Forall₂.cons (hz ⟨8, by omega⟩) (List.Forall₂.cons (hz ⟨9, by omega⟩) (List.Forall₂.cons (hz ⟨10, by omega⟩) List.Forall₂.nil))))
        hW))
      (polyMem_add hR (polyMem_bLin
        (List.Forall₂.cons (hz ⟨11, by omega⟩) (List.Forall₂.cons (hz ⟨12, by omega⟩) (List.Forall₂.cons (hz ⟨13, by omega⟩) List.Forall₂.nil)))
        hW1))
  have hM : PolyMem (evalReal55Part1 z).M (evalBall55Part1 zs).M :=
    polyMem_add hT (polyMem_bLin
      (List.Forall₂.cons (hz ⟨14, by omega⟩) (List.Forall₂.cons (hz ⟨15, by omega⟩) (List.Forall₂.cons (hz ⟨16, by omega⟩) (List.Forall₂.cons (hz ⟨17, by omega⟩) (List.Forall₂.cons (hz ⟨18, by omega⟩) List.Forall₂.nil)))))
      hV)
  have hF : PolyMem (evalReal55Part1 z).F (evalBall55Part1 zs).F :=
    polyMem_bLin
      (List.Forall₂.cons (hz ⟨19, by omega⟩) (List.Forall₂.cons (hz ⟨20, by omega⟩) (List.Forall₂.cons (hz ⟨21, by omega⟩) (List.Forall₂.cons (hz ⟨22, by omega⟩) (List.Forall₂.cons (hz ⟨23, by omega⟩) List.Forall₂.nil)))))
      hV
  have hG : PolyMem (evalReal55Part1 z).G (evalBall55Part1 zs).G :=
    polyMem_bLin
      (List.Forall₂.cons (hz ⟨24, by omega⟩) (List.Forall₂.cons (hz ⟨25, by omega⟩) (List.Forall₂.cons (hz ⟨26, by omega⟩) (List.Forall₂.cons (hz ⟨27, by omega⟩) (List.Forall₂.cons (hz ⟨28, by omega⟩) List.Forall₂.nil)))))
      hV
  have hL : PolyMem (evalReal55Part1 z).L (evalBall55Part1 zs).L :=
    polyMem_add hH (polyMem_bLin
      (List.Forall₂.cons (hz ⟨29, by omega⟩) (List.Forall₂.cons (hz ⟨30, by omega⟩) (List.Forall₂.cons (hz ⟨31, by omega⟩) (List.Forall₂.cons (hz ⟨32, by omega⟩) List.Forall₂.nil))))
      hW)
  exact ⟨hQ, hR, hH0, hH1, hH2, hH, hT, hM, hF, hG, hL⟩

lemma evalBall55Part2_sound (z : VecN 55) (zs : List B224)
    (r1 : RealPart1_55) (b1 : BallPart1_55) (h1 : Part1Mem55 r1 b1)
    (hz : ∀ i : Fin 55, (zGet zs i.val).Mem (z i)) :
    Part2Mem55 (evalReal55Part2 z r1) (evalBall55Part2 zs b1) := by
  have hX0 : PolyMem ((X : ℝ[X]) ^ 0) (pPower 0) := polyMem_power 0
  have hX1 : PolyMem ((X : ℝ[X]) ^ 1) (pPower 1) := polyMem_power 1
  have hX2 : PolyMem ((X : ℝ[X]) ^ 2) (pPower 2) := polyMem_power 2
  have hP : PolyMem (evalReal55Part2 z r1).P (evalBall55Part2 zs b1).P :=
    polyMem_sub (polyMem_sub (polyMem_add (polyMem_mul h1.M h1.M) (polyMem_mul h1.L h1.L))
      (polyMem_mul h1.F h1.F)) (polyMem_mul h1.G h1.G)
  have hD : PolyMem (evalReal55Part2 z r1).D (evalBall55Part2 zs b1).D :=
    polyMem_sub (polyMem_mul h1.M h1.L) (polyMem_mul h1.F h1.G)
  have hB40 : List.Forall₂ PolyMem
      [r1.T, r1.H, r1.R, r1.Q, X ^ 2, X ^ 1]
      [b1.T, b1.H, b1.R, b1.Q, pPower 2, pPower 1] :=
    List.Forall₂.cons h1.T (List.Forall₂.cons h1.H (List.Forall₂.cons h1.R (List.Forall₂.cons h1.Q (List.Forall₂.cons hX2 (List.Forall₂.cons hX1 List.Forall₂.nil)))))
  have hB33 := List.Forall₂.cons hD hB40
  have hlast : PolyMem (evalReal55Part2 z r1).last (evalBall55Part2 zs b1).last :=
    polyMem_mul
      (polyMem_add hP (polyMem_bLin
        (List.Forall₂.cons (hz ⟨33, by omega⟩) (List.Forall₂.cons (hz ⟨34, by omega⟩) (List.Forall₂.cons (hz ⟨35, by omega⟩) (List.Forall₂.cons (hz ⟨36, by omega⟩) (List.Forall₂.cons (hz ⟨37, by omega⟩) (List.Forall₂.cons (hz ⟨38, by omega⟩) (List.Forall₂.cons (hz ⟨39, by omega⟩) List.Forall₂.nil)))))))
        hB33))
      (polyMem_add hD (polyMem_bLin
        (List.Forall₂.cons (hz ⟨40, by omega⟩) (List.Forall₂.cons (hz ⟨41, by omega⟩) (List.Forall₂.cons (hz ⟨42, by omega⟩) (List.Forall₂.cons (hz ⟨43, by omega⟩) (List.Forall₂.cons (hz ⟨44, by omega⟩) (List.Forall₂.cons (hz ⟨45, by omega⟩) List.Forall₂.nil))))))
        hB40))
  have hB46 : List.Forall₂ PolyMem
      [(evalReal55Part2 z r1).P, (evalReal55Part2 z r1).D,
       r1.T, r1.H, r1.R, r1.Q, X ^ 2, X ^ 1, X ^ 0]
      [(evalBall55Part2 zs b1).P, (evalBall55Part2 zs b1).D,
       b1.T, b1.H, b1.R, b1.Q, pPower 2, pPower 1, pPower 0] :=
    List.Forall₂.cons hP (List.Forall₂.cons hD (List.Forall₂.cons h1.T (List.Forall₂.cons h1.H (List.Forall₂.cons h1.R (List.Forall₂.cons h1.Q (List.Forall₂.cons hX2 (List.Forall₂.cons hX1 (List.Forall₂.cons hX0 List.Forall₂.nil))))))))
  have hout : PolyMem (evalReal55Part2 z r1).out (evalBall55Part2 zs b1).out :=
    polyMem_add hlast (polyMem_bLin
      (List.Forall₂.cons (hz ⟨46, by omega⟩) (List.Forall₂.cons (hz ⟨47, by omega⟩) (List.Forall₂.cons (hz ⟨48, by omega⟩) (List.Forall₂.cons (hz ⟨49, by omega⟩) (List.Forall₂.cons (hz ⟨50, by omega⟩) (List.Forall₂.cons (hz ⟨51, by omega⟩) (List.Forall₂.cons (hz ⟨52, by omega⟩) (List.Forall₂.cons (hz ⟨53, by omega⟩) (List.Forall₂.cons (hz ⟨54, by omega⟩) List.Forall₂.nil)))))))))
      hB46)
  exact ⟨hP, hD, hlast, hout⟩

lemma pGet_map_range (f : ℕ → B224) (n j : ℕ) (hj : j < n) :
    pGet ((List.range n).map f) j = f j := by
  have h1 : ∀ (l : List ℕ) (k : ℕ) (hk : k < l.length),
      pGet (l.map f) k = f (l[k]'hk) := by
    intro l
    induction l with
    | nil => intro k hk; cases hk
    | cons x xs ih =>
      intro k hk
      cases k with
      | zero => rfl
      | succ k' => exact ih k' (Nat.lt_of_succ_lt_succ hk)
  have hlen : j < (List.range n).length := by simp [hj]
  rw [h1 (List.range n) j hlen]
  simp

theorem evalCenterRes55_sound (i : Fin 55) :
    (pGet evalCenterRes55 i.val).Mem (eight55Map z0_55 i - yStar55 i) := by
  unfold evalCenterRes55
  rw [pGet_map_range _ 55 i.val i.isLt]
  have hz : ∀ j : Fin 55, (zGet (makeCenterBalls55 0) j.val).Mem (z0_55 j) :=
    makeCenterBalls55_mem z0_55 0 (fun j => by simp)
  have h1 := evalBall55Part1_sound z0_55 (makeCenterBalls55 0) hz
  have hout := (evalBall55Part2_sound z0_55 (makeCenterBalls55 0) _ _ h1 hz).out i.val
  simpa [eight55Map, eight55Poly, evalEight55Ball, yStar55] using hout

private lemma dCoordB_mem (k i : Fin 55) :
    (dCoordB k.val i.val).Mem (if k = i then (1 : ℝ) else 0) := by
  unfold dCoordB
  by_cases h : k = i
  · subst h; simp [bOne_mem]
  · have hne : i.val ≠ k.val := fun heq => h (Fin.ext heq.symm)
    simp [h, hne, bZero_mem]

private lemma dCoordB_mem' (k i : Fin 55) :
    (dCoordB k.val i.val).Mem (if k = i then (1 : ℝ) else 0) := dCoordB_mem k i

theorem evalBoxJacCol55_sound (z : VecN 55) (hz : ∀ i : Fin 55, |z i - z0_55 i| ≤ R55)
    (k p : Fin 55) :
    (pGet (evalBoxJacCol55 k.val) p.val).Mem ((fderiv ℝ eight55Map z (Pi.single k 1)) p) := by
  -- 1. Build exact PolyDiffAt for eight55Poly at z
  let p1 := evalReal55Part1 z
  let p2 := evalReal55Part2 z p1
  let X0 : ℝ[X] := X ^ 0
  let X1 : ℝ[X] := X ^ 1
  let X2 : ℝ[X] := X ^ 2
  let dC : Fin 55 → Fin 55 → ℝ := fun i j => if j = i then 1 else 0
  have hdC : ∀ i : Fin 55, PolyDiffAt 55 (fun w => C (w i)) z (fun j => C (dC i j)) :=
    fun i => polyDiffAt_coord_C i z
  have hX0 : PolyDiffAt 55 (fun _ => X0) z (fun _ => 0) := polyDiffAt_const _ z
  have hX1 : PolyDiffAt 55 (fun _ => X1) z (fun _ => 0) := polyDiffAt_const _ z
  have hX2 : PolyDiffAt 55 (fun _ => X2) z (fun _ => 0) := polyDiffAt_const _ z
  -- dQ
  let dQ : Fin 55 → ℝ[X] := fun j => X2 * (C (dC ⟨0, by omega⟩ j) * X1)
  have hdQ : PolyDiffAt 55 (fun w => (evalReal55Part1 w).Q) z dQ := by
    have h := polyDiffAt_mul hX2 (polyDiffAt_add hX2 (polyDiffAt_C_mul (hdC ⟨0, by omega⟩) hX1))
    have h1 : (fun j => (0 : ℝ[X]) * (X2 + C (z ⟨0, by omega⟩) * X1) + X2 * (0 + (C (dC ⟨0, by omega⟩ j) * X1 + C (z ⟨0, by omega⟩) * 0))) = dQ := by
      ext j; simp [dQ]
    rw [h1] at h; exact h
  -- dR
  let d_att : Fin 55 → ℝ := fun j =>
    dC ⟨1, by omega⟩ j + (dC ⟨0, by omega⟩ j * z ⟨0, by omega⟩ + z ⟨0, by omega⟩ * dC ⟨0, by omega⟩ j)
  have hd_att : PolyDiffAt 55 (fun w => C (w ⟨1, by omega⟩ + w ⟨0, by omega⟩ * w ⟨0, by omega⟩)) z
      (fun j => C (d_att j)) := by
    have h1 := polyDiffAt_add (hdC ⟨1, by omega⟩) (polyDiffAt_mul (hdC ⟨0, by omega⟩) (hdC ⟨0, by omega⟩))
    convert h1 using 1
    · ext w; simp [map_add, map_mul]
    · ext j; simp [d_att, map_add, map_mul]
  let dR : Fin 55 → ℝ[X] := fun j =>
    X1 * (dQ j + C (d_att j) * X2) - (C (dC ⟨0, by omega⟩ j) * p1.Q + C (z ⟨0, by omega⟩) * dQ j)
  have hdR : PolyDiffAt 55 (fun w => (evalReal55Part1 w).R) z dR := by
    have h := polyDiffAt_sub
      (polyDiffAt_mul hX1 (polyDiffAt_add hdQ (polyDiffAt_C_mul hd_att hX2)))
      (polyDiffAt_C_mul (hdC ⟨0, by omega⟩) hdQ)
    have h1 : (fun j => (0 * ((evalReal55Part1 z).Q + C (z ⟨1, by omega⟩ + z ⟨0, by omega⟩ * z ⟨0, by omega⟩) * X2) +
        X1 * (dQ j + (C (d_att j) * X2 + C (z ⟨1, by omega⟩ + z ⟨0, by omega⟩ * z ⟨0, by omega⟩) * 0))) -
      (C (dC ⟨0, by omega⟩ j) * (evalReal55Part1 z).Q + C (z ⟨0, by omega⟩) * dQ j)) = dR := by
      ext j; simp [dR, p1]
    rw [h1] at h; exact h
  -- dH0, dH1, dH2, dH
  let A_H : ℝ[X] := p1.R + C (z ⟨2, by omega⟩) * p1.Q + C (z ⟨5, by omega⟩) * X1
  let B_H : ℝ[X] := p1.R + C (z ⟨3, by omega⟩) * p1.Q + C (z ⟨4, by omega⟩) * X2 + C (z ⟨6, by omega⟩) * X1
  let dA_H : Fin 55 → ℝ[X] := fun j =>
    dR j + (C (dC ⟨2, by omega⟩ j) * p1.Q + C (z ⟨2, by omega⟩) * dQ j) + C (dC ⟨5, by omega⟩ j) * X1
  let dB_H : Fin 55 → ℝ[X] := fun j =>
    dR j + (C (dC ⟨3, by omega⟩ j) * p1.Q + C (z ⟨3, by omega⟩) * dQ j) +
      C (dC ⟨4, by omega⟩ j) * X2 + C (dC ⟨6, by omega⟩ j) * X1
  have hdA_H : PolyDiffAt 55 (fun w => (evalReal55Part1 w).R + C (w ⟨2, by omega⟩) * (evalReal55Part1 w).Q + C (w ⟨5, by omega⟩) * X1) z dA_H := by
    have h := polyDiffAt_add (polyDiffAt_add hdR (polyDiffAt_C_mul (hdC ⟨2, by omega⟩) hdQ))
      (polyDiffAt_C_mul (hdC ⟨5, by omega⟩) hX1)
    have h1 : (fun j => dR j + (C (dC ⟨2, by omega⟩ j) * (evalReal55Part1 z).Q + C (z ⟨2, by omega⟩) * dQ j) +
      (C (dC ⟨5, by omega⟩ j) * X1 + C (z ⟨5, by omega⟩) * 0)) = dA_H := by
      ext j; simp [dA_H, p1]
    rw [h1] at h; exact h
  have hdB_H : PolyDiffAt 55 (fun w => (evalReal55Part1 w).R + C (w ⟨3, by omega⟩) * (evalReal55Part1 w).Q + C (w ⟨4, by omega⟩) * X2 + C (w ⟨6, by omega⟩) * X1) z dB_H := by
    have h := polyDiffAt_add
      (polyDiffAt_add (polyDiffAt_add hdR (polyDiffAt_C_mul (hdC ⟨3, by omega⟩) hdQ))
        (polyDiffAt_C_mul (hdC ⟨4, by omega⟩) hX2))
      (polyDiffAt_C_mul (hdC ⟨6, by omega⟩) hX1)
    have h1 : (fun j => dR j + (C (dC ⟨3, by omega⟩ j) * (evalReal55Part1 z).Q + C (z ⟨3, by omega⟩) * dQ j) +
      (C (dC ⟨4, by omega⟩ j) * X2 + C (z ⟨4, by omega⟩) * 0) +
      (C (dC ⟨6, by omega⟩ j) * X1 + C (z ⟨6, by omega⟩) * 0)) = dB_H := by
      ext j; simp [dB_H, p1]
    rw [h1] at h; exact h
  let dH0 : Fin 55 → ℝ[X] := fun j => dA_H j * B_H + A_H * dB_H j
  have hdH0 : PolyDiffAt 55 (fun w => (evalReal55Part1 w).H0) z dH0 := polyDiffAt_mul hdA_H hdB_H
  let dH1 : Fin 55 → ℝ[X] := fun j => dH0 j - (C ((dH0 j).coeff 5) * p1.R + C (p1.H0.coeff 5) * dR j)
  have hdH1 : PolyDiffAt 55 (fun w => (evalReal55Part1 w).H1) z dH1 := polyDiffAt_rSubCoeff 5 hdH0 hdR
  let dH2 : Fin 55 → ℝ[X] := fun j => dH1 j - (C ((dH1 j).coeff 4) * p1.Q + C (p1.H1.coeff 4) * dQ j)
  have hdH2 : PolyDiffAt 55 (fun w => (evalReal55Part1 w).H2) z dH2 := polyDiffAt_rSubCoeff 4 hdH1 hdQ
  let dH : Fin 55 → ℝ[X] := fun j => dH2 j - C ((dH2 j).coeff 2) * X2
  have hdH : PolyDiffAt 55 (fun w => (evalReal55Part1 w).H) z dH := by
    have h := polyDiffAt_rSubCoeff 2 hdH2 hX2
    have h1 : (fun j => dH2 j - (C ((dH2 j).coeff 2) * X2 + C ((evalReal55Part1 z).H2.coeff 2) * 0)) = dH := by
      ext j; simp [dH]
    rw [h1] at h; exact h
  -- W, V bases
  have hdW : List.Forall₂ (fun P dP => PolyDiffAt 55 P z dP)
      [fun w => (evalReal55Part1 w).R, fun w => (evalReal55Part1 w).Q, fun _ => X2, fun _ => X1]
      [dR, dQ, fun _ => 0, fun _ => 0] :=
    List.Forall₂.cons hdR (List.Forall₂.cons hdQ (List.Forall₂.cons hX2 (List.Forall₂.cons hX1 List.Forall₂.nil)))
  have hdW1 : List.Forall₂ (fun P dP => PolyDiffAt 55 P z dP)
      [fun w => (evalReal55Part1 w).Q, fun _ => X2, fun _ => X1]
      [dQ, fun _ => 0, fun _ => 0] :=
    List.Forall₂.cons hdQ (List.Forall₂.cons hX2 (List.Forall₂.cons hX1 List.Forall₂.nil))
  have hdV : List.Forall₂ (fun P dP => PolyDiffAt 55 P z dP)
      [fun w => (evalReal55Part1 w).H, fun w => (evalReal55Part1 w).R, fun w => (evalReal55Part1 w).Q, fun _ => X2, fun _ => X1]
      [dH, dR, dQ, fun _ => 0, fun _ => 0] :=
    List.Forall₂.cons hdH hdW
  -- dT
  let z7_11 := [z ⟨7, by omega⟩, z ⟨8, by omega⟩, z ⟨9, by omega⟩, z ⟨10, by omega⟩]
  let dz7_11 : Fin 55 → List ℝ := fun j => [dC ⟨7, by omega⟩ j, dC ⟨8, by omega⟩ j, dC ⟨9, by omega⟩ j, dC ⟨10, by omega⟩ j]
  let z11_14 := [z ⟨11, by omega⟩, z ⟨12, by omega⟩, z ⟨13, by omega⟩]
  let dz11_14 : Fin 55 → List ℝ := fun j => [dC ⟨11, by omega⟩ j, dC ⟨12, by omega⟩ j, dC ⟨13, by omega⟩ j]
  let W := [p1.R, p1.Q, X2, X1]
  let dW : Fin 55 → List ℝ[X] := fun j => [dR j, dQ j, 0, 0]
  let V := [p1.H, p1.R, p1.Q, X2, X1]
  let dV : Fin 55 → List ℝ[X] := fun j => [dH j, dR j, dQ j, 0, 0]
  let A_T := p1.H + rLin z7_11 W
  let B_T := p1.R + rLin z11_14 [p1.Q, X2, X1]
  let dA_T : Fin 55 → ℝ[X] := fun j => dH j + drLin z7_11 (dz7_11 j) W (dW j)
  let dB_T : Fin 55 → ℝ[X] := fun j => dR j + drLin z11_14 (dz11_14 j) [p1.Q, X2, X1] [dQ j, 0, 0]
  let dT : Fin 55 → ℝ[X] := fun j => dA_T j * B_T + A_T * dB_T j
  have hdT : PolyDiffAt 55 (fun w => (evalReal55Part1 w).T) z dT :=
    polyDiffAt_mul
      (polyDiffAt_add hdH (polyDiffAt_rLin
        [fun w => w ⟨7, by omega⟩, fun w => w ⟨8, by omega⟩, fun w => w ⟨9, by omega⟩, fun w => w ⟨10, by omega⟩]
        [dC ⟨7, by omega⟩, dC ⟨8, by omega⟩, dC ⟨9, by omega⟩, dC ⟨10, by omega⟩]
        _ _ (List.Forall₂.cons (hdC _) (List.Forall₂.cons (hdC _) (List.Forall₂.cons (hdC _) (List.Forall₂.cons (hdC _) List.Forall₂.nil)))) hdW))
      (polyDiffAt_add hdR (polyDiffAt_rLin
        [fun w => w ⟨11, by omega⟩, fun w => w ⟨12, by omega⟩, fun w => w ⟨13, by omega⟩]
        [dC ⟨11, by omega⟩, dC ⟨12, by omega⟩, dC ⟨13, by omega⟩]
        _ _ (List.Forall₂.cons (hdC _) (List.Forall₂.cons (hdC _) (List.Forall₂.cons (hdC _) List.Forall₂.nil))) hdW1))
  -- dM, dF, dG, dL
  let z14_19 := [z ⟨14, by omega⟩, z ⟨15, by omega⟩, z ⟨16, by omega⟩, z ⟨17, by omega⟩, z ⟨18, by omega⟩]
  let dz14_19 : Fin 55 → List ℝ := fun j => [dC ⟨14, by omega⟩ j, dC ⟨15, by omega⟩ j, dC ⟨16, by omega⟩ j, dC ⟨17, by omega⟩ j, dC ⟨18, by omega⟩ j]
  let z19_24 := [z ⟨19, by omega⟩, z ⟨20, by omega⟩, z ⟨21, by omega⟩, z ⟨22, by omega⟩, z ⟨23, by omega⟩]
  let dz19_24 : Fin 55 → List ℝ := fun j => [dC ⟨19, by omega⟩ j, dC ⟨20, by omega⟩ j, dC ⟨21, by omega⟩ j, dC ⟨22, by omega⟩ j, dC ⟨23, by omega⟩ j]
  let z24_29 := [z ⟨24, by omega⟩, z ⟨25, by omega⟩, z ⟨26, by omega⟩, z ⟨27, by omega⟩, z ⟨28, by omega⟩]
  let dz24_29 : Fin 55 → List ℝ := fun j => [dC ⟨24, by omega⟩ j, dC ⟨25, by omega⟩ j, dC ⟨26, by omega⟩ j, dC ⟨27, by omega⟩ j, dC ⟨28, by omega⟩ j]
  let z29_33 := [z ⟨29, by omega⟩, z ⟨30, by omega⟩, z ⟨31, by omega⟩, z ⟨32, by omega⟩]
  let dz29_33 : Fin 55 → List ℝ := fun j => [dC ⟨29, by omega⟩ j, dC ⟨30, by omega⟩ j, dC ⟨31, by omega⟩ j, dC ⟨32, by omega⟩ j]
  let dM : Fin 55 → ℝ[X] := fun j => dT j + drLin z14_19 (dz14_19 j) V (dV j)
  let dF : Fin 55 → ℝ[X] := fun j => drLin z19_24 (dz19_24 j) V (dV j)
  let dG : Fin 55 → ℝ[X] := fun j => drLin z24_29 (dz24_29 j) V (dV j)
  let dL : Fin 55 → ℝ[X] := fun j => dH j + drLin z29_33 (dz29_33 j) W (dW j)
  have hdM : PolyDiffAt 55 (fun w => (evalReal55Part1 w).M) z dM :=
    polyDiffAt_add hdT (polyDiffAt_rLin
      [fun w => w ⟨14, by omega⟩, fun w => w ⟨15, by omega⟩, fun w => w ⟨16, by omega⟩, fun w => w ⟨17, by omega⟩, fun w => w ⟨18, by omega⟩]
      [dC ⟨14, by omega⟩, dC ⟨15, by omega⟩, dC ⟨16, by omega⟩, dC ⟨17, by omega⟩, dC ⟨18, by omega⟩]
      _ _ (List.Forall₂.cons (hdC _) (List.Forall₂.cons (hdC _) (List.Forall₂.cons (hdC _) (List.Forall₂.cons (hdC _) (List.Forall₂.cons (hdC _) List.Forall₂.nil))))) hdV)
  have hdF : PolyDiffAt 55 (fun w => (evalReal55Part1 w).F) z dF :=
    polyDiffAt_rLin
      [fun w => w ⟨19, by omega⟩, fun w => w ⟨20, by omega⟩, fun w => w ⟨21, by omega⟩, fun w => w ⟨22, by omega⟩, fun w => w ⟨23, by omega⟩]
      [dC ⟨19, by omega⟩, dC ⟨20, by omega⟩, dC ⟨21, by omega⟩, dC ⟨22, by omega⟩, dC ⟨23, by omega⟩]
      _ _ (List.Forall₂.cons (hdC _) (List.Forall₂.cons (hdC _) (List.Forall₂.cons (hdC _) (List.Forall₂.cons (hdC _) (List.Forall₂.cons (hdC _) List.Forall₂.nil))))) hdV
  have hdG : PolyDiffAt 55 (fun w => (evalReal55Part1 w).G) z dG :=
    polyDiffAt_rLin
      [fun w => w ⟨24, by omega⟩, fun w => w ⟨25, by omega⟩, fun w => w ⟨26, by omega⟩, fun w => w ⟨27, by omega⟩, fun w => w ⟨28, by omega⟩]
      [dC ⟨24, by omega⟩, dC ⟨25, by omega⟩, dC ⟨26, by omega⟩, dC ⟨27, by omega⟩, dC ⟨28, by omega⟩]
      _ _ (List.Forall₂.cons (hdC _) (List.Forall₂.cons (hdC _) (List.Forall₂.cons (hdC _) (List.Forall₂.cons (hdC _) (List.Forall₂.cons (hdC _) List.Forall₂.nil))))) hdV
  have hdL : PolyDiffAt 55 (fun w => (evalReal55Part1 w).L) z dL :=
    polyDiffAt_add hdH (polyDiffAt_rLin
      [fun w => w ⟨29, by omega⟩, fun w => w ⟨30, by omega⟩, fun w => w ⟨31, by omega⟩, fun w => w ⟨32, by omega⟩]
      [dC ⟨29, by omega⟩, dC ⟨30, by omega⟩, dC ⟨31, by omega⟩, dC ⟨32, by omega⟩]
      _ _ (List.Forall₂.cons (hdC _) (List.Forall₂.cons (hdC _) (List.Forall₂.cons (hdC _) (List.Forall₂.cons (hdC _) List.Forall₂.nil)))) hdW)
  -- dP, dD, dlast, dout
  let dP : Fin 55 → ℝ[X] := fun j =>
    (dM j * p1.M + p1.M * dM j) + (dL j * p1.L + p1.L * dL j) -
      (dF j * p1.F + p1.F * dF j) - (dG j * p1.G + p1.G * dG j)
  let dD : Fin 55 → ℝ[X] := fun j => (dM j * p1.L + p1.M * dL j) - (dF j * p1.G + p1.F * dG j)
  have hdP : PolyDiffAt 55 (fun w => (evalReal55Part2 w (evalReal55Part1 w)).P) z dP :=
    polyDiffAt_sub (polyDiffAt_sub (polyDiffAt_add (polyDiffAt_mul hdM hdM) (polyDiffAt_mul hdL hdL))
      (polyDiffAt_mul hdF hdF)) (polyDiffAt_mul hdG hdG)
  have hdD : PolyDiffAt 55 (fun w => (evalReal55Part2 w (evalReal55Part1 w)).D) z dD :=
    polyDiffAt_sub (polyDiffAt_mul hdM hdL) (polyDiffAt_mul hdF hdG)
  have hdB40 : List.Forall₂ (fun P dP => PolyDiffAt 55 P z dP)
      [fun w => (evalReal55Part1 w).T, fun w => (evalReal55Part1 w).H, fun w => (evalReal55Part1 w).R, fun w => (evalReal55Part1 w).Q, fun _ => X2, fun _ => X1]
      [dT, dH, dR, dQ, fun _ => 0, fun _ => 0] :=
    List.Forall₂.cons hdT hdV
  have hdB33 : List.Forall₂ (fun P dP => PolyDiffAt 55 P z dP)
      [fun w => (evalReal55Part2 w (evalReal55Part1 w)).D, fun w => (evalReal55Part1 w).T, fun w => (evalReal55Part1 w).H, fun w => (evalReal55Part1 w).R, fun w => (evalReal55Part1 w).Q, fun _ => X2, fun _ => X1]
      [dD, dT, dH, dR, dQ, fun _ => 0, fun _ => 0] :=
    List.Forall₂.cons hdD hdB40
  have hdB46 : List.Forall₂ (fun P dP => PolyDiffAt 55 P z dP)
      [fun w => (evalReal55Part2 w (evalReal55Part1 w)).P, fun w => (evalReal55Part2 w (evalReal55Part1 w)).D,
       fun w => (evalReal55Part1 w).T, fun w => (evalReal55Part1 w).H, fun w => (evalReal55Part1 w).R,
       fun w => (evalReal55Part1 w).Q, fun _ => X2, fun _ => X1, fun _ => X0]
      [dP, dD, dT, dH, dR, dQ, fun _ => 0, fun _ => 0, fun _ => 0] :=
    List.Forall₂.cons hdP (List.Forall₂.cons hdD (List.Forall₂.cons hdT (List.Forall₂.cons hdH (List.Forall₂.cons hdR (List.Forall₂.cons hdQ (List.Forall₂.cons hX2 (List.Forall₂.cons hX1 (List.Forall₂.cons hX0 List.Forall₂.nil))))))))
  let z33_40 := [z ⟨33, by omega⟩, z ⟨34, by omega⟩, z ⟨35, by omega⟩, z ⟨36, by omega⟩, z ⟨37, by omega⟩, z ⟨38, by omega⟩, z ⟨39, by omega⟩]
  let dz33_40 : Fin 55 → List ℝ := fun j => [dC ⟨33, by omega⟩ j, dC ⟨34, by omega⟩ j, dC ⟨35, by omega⟩ j, dC ⟨36, by omega⟩ j, dC ⟨37, by omega⟩ j, dC ⟨38, by omega⟩ j, dC ⟨39, by omega⟩ j]
  let z40_46 := [z ⟨40, by omega⟩, z ⟨41, by omega⟩, z ⟨42, by omega⟩, z ⟨43, by omega⟩, z ⟨44, by omega⟩, z ⟨45, by omega⟩]
  let dz40_46 : Fin 55 → List ℝ := fun j => [dC ⟨40, by omega⟩ j, dC ⟨41, by omega⟩ j, dC ⟨42, by omega⟩ j, dC ⟨43, by omega⟩ j, dC ⟨44, by omega⟩ j, dC ⟨45, by omega⟩ j]
  let z46_55 := [z ⟨46, by omega⟩, z ⟨47, by omega⟩, z ⟨48, by omega⟩, z ⟨49, by omega⟩, z ⟨50, by omega⟩, z ⟨51, by omega⟩, z ⟨52, by omega⟩, z ⟨53, by omega⟩, z ⟨54, by omega⟩]
  let dz46_55 : Fin 55 → List ℝ := fun j => [dC ⟨46, by omega⟩ j, dC ⟨47, by omega⟩ j, dC ⟨48, by omega⟩ j, dC ⟨49, by omega⟩ j, dC ⟨50, by omega⟩ j, dC ⟨51, by omega⟩ j, dC ⟨52, by omega⟩ j, dC ⟨53, by omega⟩ j, dC ⟨54, by omega⟩ j]
  let A_last := p2.P + rLin z33_40 [p2.D, p1.T, p1.H, p1.R, p1.Q, X2, X1]
  let B_last := p2.D + rLin z40_46 [p1.T, p1.H, p1.R, p1.Q, X2, X1]
  let dA_last : Fin 55 → ℝ[X] := fun j => dP j + drLin z33_40 (dz33_40 j) [p2.D, p1.T, p1.H, p1.R, p1.Q, X2, X1] [dD j, dT j, dH j, dR j, dQ j, 0, 0]
  let dB_last : Fin 55 → ℝ[X] := fun j => dD j + drLin z40_46 (dz40_46 j) [p1.T, p1.H, p1.R, p1.Q, X2, X1] [dT j, dH j, dR j, dQ j, 0, 0]
  let dlast : Fin 55 → ℝ[X] := fun j => dA_last j * B_last + A_last * dB_last j
  let dout : Fin 55 → ℝ[X] := fun j => dlast j + drLin z46_55 (dz46_55 j) [p2.P, p2.D, p1.T, p1.H, p1.R, p1.Q, X2, X1, X0] [dP j, dD j, dT j, dH j, dR j, dQ j, 0, 0, 0]
  have hdlast : PolyDiffAt 55 (fun w => (evalReal55Part2 w (evalReal55Part1 w)).last) z dlast :=
    polyDiffAt_mul
      (polyDiffAt_add hdP (polyDiffAt_rLin
        [fun w => w ⟨33, by omega⟩, fun w => w ⟨34, by omega⟩, fun w => w ⟨35, by omega⟩, fun w => w ⟨36, by omega⟩, fun w => w ⟨37, by omega⟩, fun w => w ⟨38, by omega⟩, fun w => w ⟨39, by omega⟩]
        [dC ⟨33, by omega⟩, dC ⟨34, by omega⟩, dC ⟨35, by omega⟩, dC ⟨36, by omega⟩, dC ⟨37, by omega⟩, dC ⟨38, by omega⟩, dC ⟨39, by omega⟩]
        _ _ (List.Forall₂.cons (hdC _) (List.Forall₂.cons (hdC _) (List.Forall₂.cons (hdC _) (List.Forall₂.cons (hdC _) (List.Forall₂.cons (hdC _) (List.Forall₂.cons (hdC _) (List.Forall₂.cons (hdC _) List.Forall₂.nil))))))) hdB33))
      (polyDiffAt_add hdD (polyDiffAt_rLin
        [fun w => w ⟨40, by omega⟩, fun w => w ⟨41, by omega⟩, fun w => w ⟨42, by omega⟩, fun w => w ⟨43, by omega⟩, fun w => w ⟨44, by omega⟩, fun w => w ⟨45, by omega⟩]
        [dC ⟨40, by omega⟩, dC ⟨41, by omega⟩, dC ⟨42, by omega⟩, dC ⟨43, by omega⟩, dC ⟨44, by omega⟩, dC ⟨45, by omega⟩]
        _ _ (List.Forall₂.cons (hdC _) (List.Forall₂.cons (hdC _) (List.Forall₂.cons (hdC _) (List.Forall₂.cons (hdC _) (List.Forall₂.cons (hdC _) (List.Forall₂.cons (hdC _) List.Forall₂.nil)))))) hdB40))
  have hdout : PolyDiffAt 55 eight55Poly z dout :=
    polyDiffAt_add hdlast (polyDiffAt_rLin
      [fun w => w ⟨46, by omega⟩, fun w => w ⟨47, by omega⟩, fun w => w ⟨48, by omega⟩, fun w => w ⟨49, by omega⟩, fun w => w ⟨50, by omega⟩, fun w => w ⟨51, by omega⟩, fun w => w ⟨52, by omega⟩, fun w => w ⟨53, by omega⟩, fun w => w ⟨54, by omega⟩]
      [dC ⟨46, by omega⟩, dC ⟨47, by omega⟩, dC ⟨48, by omega⟩, dC ⟨49, by omega⟩, dC ⟨50, by omega⟩, dC ⟨51, by omega⟩, dC ⟨52, by omega⟩, dC ⟨53, by omega⟩, dC ⟨54, by omega⟩]
      _ _ (List.Forall₂.cons (hdC _) (List.Forall₂.cons (hdC _) (List.Forall₂.cons (hdC _) (List.Forall₂.cons (hdC _) (List.Forall₂.cons (hdC _) (List.Forall₂.cons (hdC _) (List.Forall₂.cons (hdC _) (List.Forall₂.cons (hdC _) (List.Forall₂.cons (hdC _) List.Forall₂.nil))))))))) hdB46)
  have hfderiv : ((fderiv ℝ eight55Map z) (Pi.single k 1)) p = (dout k).coeff p.val := by
    have h := fderiv_single_of_polyDiffAt hdout (fun i : Fin 55 => i.val) (fun _ => 0) k p
    have hfn : (fun w (i : Fin 55) => (eight55Poly w).coeff i.val - (0 : ℝ)) = eight55Map := by
      ext w i; simp [eight55Map]
    rw [hfn] at h
    exact h
  rw [hfderiv]
  -- 2. Prove PolyMem (dout k) on the box
  unfold evalBoxJacCol55 evalEight55JacColFrom
  rw [pGet_map_range _ 55 p.val p.isLt]
  set zs := makeCenterBalls55 boxRad55
  have hrad_eq : (boxRad55 : ℝ) / U224R = R55 := by
    unfold boxRad55 U224R R55; norm_num
  have hzs : ∀ i : Fin 55, (zGet zs i.val).Mem (z i) :=
    makeCenterBalls55_mem z boxRad55 (fun i => by rw [hrad_eq]; exact hz i)
  have hp1 := evalBall55Part1_sound z zs hzs
  have hp2 := evalBall55Part2_sound z zs _ _ hp1 hzs
  have hX0m : PolyMem X0 (pPower 0) := polyMem_power 0
  have hX1m : PolyMem X1 (pPower 1) := polyMem_power 1
  have hX2m : PolyMem X2 (pPower 2) := polyMem_power 2
  have hZm : PolyMem (0 : ℝ[X]) [] := polyMem_zero
  have hdc : ∀ i : Fin 55, (dCoordB k.val i.val).Mem (dC i k) := fun i => dCoordB_mem k i
  have hdQm : PolyMem (dQ k) (pMul (pPower 2) (pScale (dCoordB k.val 0) (pPower 1))) :=
    polyMem_mul hX2m (polyMem_scale (hdc ⟨0, by omega⟩) hX1m)
  have hd_attm : (bAdd (dCoordB k.val 1) (bAdd (bMul (dCoordB k.val 0) (zGet zs 0)) (bMul (zGet zs 0) (dCoordB k.val 0)))).Mem (d_att k) :=
    bAdd_mem (hdc ⟨1, by omega⟩) (bAdd_mem (bMul_mem (hdc ⟨0, by omega⟩) (hzs ⟨0, by omega⟩)) (bMul_mem (hzs ⟨0, by omega⟩) (hdc ⟨0, by omega⟩)))
  have hdRm : PolyMem (dR k) _ :=
    polyMem_sub (polyMem_mul hX1m (polyMem_add hdQm (polyMem_scale hd_attm hX2m)))
      (polyMem_add (polyMem_scale (hdc ⟨0, by omega⟩) hp1.Q) (polyMem_scale (hzs ⟨0, by omega⟩) hdQm))
  have hAHm : PolyMem A_H _ :=
    polyMem_add (polyMem_add hp1.R (polyMem_scale (hzs ⟨2, by omega⟩) hp1.Q)) (polyMem_scale (hzs ⟨5, by omega⟩) hX1m)
  have hBHm : PolyMem B_H _ :=
    polyMem_add (polyMem_add (polyMem_add hp1.R (polyMem_scale (hzs ⟨3, by omega⟩) hp1.Q)) (polyMem_scale (hzs ⟨4, by omega⟩) hX2m)) (polyMem_scale (hzs ⟨6, by omega⟩) hX1m)
  have hdAHm : PolyMem (dA_H k) _ :=
    polyMem_add (polyMem_add hdRm (polyMem_add (polyMem_scale (hdc ⟨2, by omega⟩) hp1.Q) (polyMem_scale (hzs ⟨2, by omega⟩) hdQm))) (polyMem_scale (hdc ⟨5, by omega⟩) hX1m)
  have hdBHm : PolyMem (dB_H k) _ :=
    polyMem_add (polyMem_add (polyMem_add hdRm (polyMem_add (polyMem_scale (hdc ⟨3, by omega⟩) hp1.Q) (polyMem_scale (hzs ⟨3, by omega⟩) hdQm))) (polyMem_scale (hdc ⟨4, by omega⟩) hX2m)) (polyMem_scale (hdc ⟨6, by omega⟩) hX1m)
  have hdH0m : PolyMem (dH0 k) _ := polyMem_add (polyMem_mul hdAHm hBHm) (polyMem_mul hAHm hdBHm)
  have hdH1m : PolyMem (dH1 k) _ :=
    polyMem_sub hdH0m (polyMem_add (polyMem_scale (hdH0m 5) hp1.R) (polyMem_scale (hp1.H0 5) hdRm))
  have hdH2m : PolyMem (dH2 k) _ :=
    polyMem_sub hdH1m (polyMem_add (polyMem_scale (hdH1m 4) hp1.Q) (polyMem_scale (hp1.H1 4) hdQm))
  have hdHm : PolyMem (dH k) _ := polyMem_sub hdH2m (polyMem_scale (hdH2m 2) hX2m)
  have hWm : List.Forall₂ PolyMem W [(evalBall55Part1 zs).R, (evalBall55Part1 zs).Q, pPower 2, pPower 1] :=
    List.Forall₂.cons hp1.R (List.Forall₂.cons hp1.Q (List.Forall₂.cons hX2m (List.Forall₂.cons hX1m List.Forall₂.nil)))
  have hdWm : List.Forall₂ PolyMem (dW k) [_, _, [], []] :=
    List.Forall₂.cons hdRm (List.Forall₂.cons hdQm (List.Forall₂.cons hZm (List.Forall₂.cons hZm List.Forall₂.nil)))
  have hW1m := List.Forall₂.cons hp1.Q (List.Forall₂.cons hX2m (List.Forall₂.cons hX1m List.Forall₂.nil))
  have hdW1m := List.Forall₂.cons hdQm (List.Forall₂.cons hZm (List.Forall₂.cons hZm List.Forall₂.nil))
  have hVm := List.Forall₂.cons hp1.H hWm
  have hdVm := List.Forall₂.cons hdHm hdWm
  have hATm : PolyMem A_T _ :=
    polyMem_add hp1.H (polyMem_bLin (List.Forall₂.cons (hzs _) (List.Forall₂.cons (hzs _) (List.Forall₂.cons (hzs _) (List.Forall₂.cons (hzs _) List.Forall₂.nil)))) hWm)
  have hBTm : PolyMem B_T _ :=
    polyMem_add hp1.R (polyMem_bLin (List.Forall₂.cons (hzs _) (List.Forall₂.cons (hzs _) (List.Forall₂.cons (hzs _) List.Forall₂.nil))) hW1m)
  have hdATm : PolyMem (dA_T k) _ :=
    polyMem_add hdHm (polyMem_dbLin
      (List.Forall₂.cons (hzs _) (List.Forall₂.cons (hzs _) (List.Forall₂.cons (hzs _) (List.Forall₂.cons (hzs _) List.Forall₂.nil))))
      (List.Forall₂.cons (hdc _) (List.Forall₂.cons (hdc _) (List.Forall₂.cons (hdc _) (List.Forall₂.cons (hdc _) List.Forall₂.nil))))
      hWm hdWm)
  have hdBTm : PolyMem (dB_T k) _ :=
    polyMem_add hdRm (polyMem_dbLin
      (List.Forall₂.cons (hzs _) (List.Forall₂.cons (hzs _) (List.Forall₂.cons (hzs _) List.Forall₂.nil)))
      (List.Forall₂.cons (hdc _) (List.Forall₂.cons (hdc _) (List.Forall₂.cons (hdc _) List.Forall₂.nil)))
      hW1m hdW1m)
  have hdTm : PolyMem (dT k) _ := polyMem_add (polyMem_mul hdATm hBTm) (polyMem_mul hATm hdBTm)
  have hdMm : PolyMem (dM k) _ :=
    polyMem_add hdTm (polyMem_dbLin
      (List.Forall₂.cons (hzs _) (List.Forall₂.cons (hzs _) (List.Forall₂.cons (hzs _) (List.Forall₂.cons (hzs _) (List.Forall₂.cons (hzs _) List.Forall₂.nil)))))
      (List.Forall₂.cons (hdc _) (List.Forall₂.cons (hdc _) (List.Forall₂.cons (hdc _) (List.Forall₂.cons (hdc _) (List.Forall₂.cons (hdc _) List.Forall₂.nil)))))
      hVm hdVm)
  have hdFm : PolyMem (dF k) _ :=
    polyMem_dbLin
      (List.Forall₂.cons (hzs _) (List.Forall₂.cons (hzs _) (List.Forall₂.cons (hzs _) (List.Forall₂.cons (hzs _) (List.Forall₂.cons (hzs _) List.Forall₂.nil)))))
      (List.Forall₂.cons (hdc _) (List.Forall₂.cons (hdc _) (List.Forall₂.cons (hdc _) (List.Forall₂.cons (hdc _) (List.Forall₂.cons (hdc _) List.Forall₂.nil)))))
      hVm hdVm
  have hdGm : PolyMem (dG k) _ :=
    polyMem_dbLin
      (List.Forall₂.cons (hzs _) (List.Forall₂.cons (hzs _) (List.Forall₂.cons (hzs _) (List.Forall₂.cons (hzs _) (List.Forall₂.cons (hzs _) List.Forall₂.nil)))))
      (List.Forall₂.cons (hdc _) (List.Forall₂.cons (hdc _) (List.Forall₂.cons (hdc _) (List.Forall₂.cons (hdc _) (List.Forall₂.cons (hdc _) List.Forall₂.nil)))))
      hVm hdVm
  have hdLm : PolyMem (dL k) _ :=
    polyMem_add hdHm (polyMem_dbLin
      (List.Forall₂.cons (hzs _) (List.Forall₂.cons (hzs _) (List.Forall₂.cons (hzs _) (List.Forall₂.cons (hzs _) List.Forall₂.nil))))
      (List.Forall₂.cons (hdc _) (List.Forall₂.cons (hdc _) (List.Forall₂.cons (hdc _) (List.Forall₂.cons (hdc _) List.Forall₂.nil))))
      hWm hdWm)
  have hdPm : PolyMem (dP k) _ :=
    polyMem_sub (polyMem_sub (polyMem_add (polyMem_add (polyMem_mul hdMm hp1.M) (polyMem_mul hp1.M hdMm))
      (polyMem_add (polyMem_mul hdLm hp1.L) (polyMem_mul hp1.L hdLm)))
      (polyMem_add (polyMem_mul hdFm hp1.F) (polyMem_mul hp1.F hdFm)))
      (polyMem_add (polyMem_mul hdGm hp1.G) (polyMem_mul hp1.G hdGm))
  have hdDm : PolyMem (dD k) _ :=
    polyMem_sub (polyMem_add (polyMem_mul hdMm hp1.L) (polyMem_mul hp1.M hdLm))
      (polyMem_add (polyMem_mul hdFm hp1.G) (polyMem_mul hp1.F hdGm))
  have hB40m := List.Forall₂.cons hp1.T hVm
  have hdB40m := List.Forall₂.cons hdTm hdVm
  have hB33m := List.Forall₂.cons hp2.D hB40m
  have hdB33m := List.Forall₂.cons hdDm hdB40m
  have hB46m := List.Forall₂.cons hp2.P (List.Forall₂.cons hp2.D (List.Forall₂.cons hp1.T (List.Forall₂.cons hp1.H (List.Forall₂.cons hp1.R (List.Forall₂.cons hp1.Q (List.Forall₂.cons hX2m (List.Forall₂.cons hX1m (List.Forall₂.cons hX0m List.Forall₂.nil))))))))
  have hdB46m := List.Forall₂.cons hdPm (List.Forall₂.cons hdDm (List.Forall₂.cons hdTm (List.Forall₂.cons hdHm (List.Forall₂.cons hdRm (List.Forall₂.cons hdQm (List.Forall₂.cons hZm (List.Forall₂.cons hZm (List.Forall₂.cons hZm List.Forall₂.nil))))))))
  have hAlastm : PolyMem A_last _ :=
    polyMem_add hp2.P (polyMem_bLin (List.Forall₂.cons (hzs _) (List.Forall₂.cons (hzs _) (List.Forall₂.cons (hzs _) (List.Forall₂.cons (hzs _) (List.Forall₂.cons (hzs _) (List.Forall₂.cons (hzs _) (List.Forall₂.cons (hzs _) List.Forall₂.nil))))))) hB33m)
  have hBlastm : PolyMem B_last _ :=
    polyMem_add hp2.D (polyMem_bLin (List.Forall₂.cons (hzs _) (List.Forall₂.cons (hzs _) (List.Forall₂.cons (hzs _) (List.Forall₂.cons (hzs _) (List.Forall₂.cons (hzs _) (List.Forall₂.cons (hzs _) List.Forall₂.nil)))))) hB40m)
  have hdAlastm : PolyMem (dA_last k) _ :=
    polyMem_add hdPm (polyMem_dbLin
      (List.Forall₂.cons (hzs _) (List.Forall₂.cons (hzs _) (List.Forall₂.cons (hzs _) (List.Forall₂.cons (hzs _) (List.Forall₂.cons (hzs _) (List.Forall₂.cons (hzs _) (List.Forall₂.cons (hzs _) List.Forall₂.nil)))))))
      (List.Forall₂.cons (hdc _) (List.Forall₂.cons (hdc _) (List.Forall₂.cons (hdc _) (List.Forall₂.cons (hdc _) (List.Forall₂.cons (hdc _) (List.Forall₂.cons (hdc _) (List.Forall₂.cons (hdc _) List.Forall₂.nil)))))))
      hB33m hdB33m)
  have hdBlastm : PolyMem (dB_last k) _ :=
    polyMem_add hdDm (polyMem_dbLin
      (List.Forall₂.cons (hzs _) (List.Forall₂.cons (hzs _) (List.Forall₂.cons (hzs _) (List.Forall₂.cons (hzs _) (List.Forall₂.cons (hzs _) (List.Forall₂.cons (hzs _) List.Forall₂.nil))))))
      (List.Forall₂.cons (hdc _) (List.Forall₂.cons (hdc _) (List.Forall₂.cons (hdc _) (List.Forall₂.cons (hdc _) (List.Forall₂.cons (hdc _) (List.Forall₂.cons (hdc _) List.Forall₂.nil))))))
      hB40m hdB40m)
  have hdlastm : PolyMem (dlast k) _ := polyMem_add (polyMem_mul hdAlastm hBlastm) (polyMem_mul hAlastm hdBlastm)
  have hdoutm : PolyMem (dout k) _ :=
    polyMem_add hdlastm (polyMem_dbLin
      (List.Forall₂.cons (hzs _) (List.Forall₂.cons (hzs _) (List.Forall₂.cons (hzs _) (List.Forall₂.cons (hzs _) (List.Forall₂.cons (hzs _) (List.Forall₂.cons (hzs _) (List.Forall₂.cons (hzs _) (List.Forall₂.cons (hzs _) (List.Forall₂.cons (hzs _) List.Forall₂.nil)))))))))
      (List.Forall₂.cons (hdc _) (List.Forall₂.cons (hdc _) (List.Forall₂.cons (hdc _) (List.Forall₂.cons (hdc _) (List.Forall₂.cons (hdc _) (List.Forall₂.cons (hdc _) (List.Forall₂.cons (hdc _) (List.Forall₂.cons (hdc _) (List.Forall₂.cons (hdc _) List.Forall₂.nil)))))))))
      hB46m hdB46m)
  exact hdoutm p.val

end Ch6Upper.Eight55
