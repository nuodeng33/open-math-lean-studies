module

public import MatrixCertificates.MultiplicationChartDiscard
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

@[expose] public section

/-! When at most four of the first five available symbols are multiplied,
the pure degree-eight prefix cannot vary the ten highest coefficients freely.
-/
namespace MultiplicationBudget.HighStrip
open Polynomial
noncomputable section

def topBasis (g h : ℝ[X]) : Fin 5 → ℝ[X] :=
  ![h^4,h^3,h^3*X,h^3*X^2,h^3*g]

def topSpace (g h : ℝ[X]) : Submodule ℝ ℝ[X] :=
  Polynomial.degreeLE ℝ 22 ⊔ Submodule.span ℝ (Set.range (topBasis g h))

private theorem member (g h : ℝ[X]) (i : Fin 5) : topBasis g h i ∈ topSpace g h :=
  Submodule.mem_sup_right (Submodule.subset_span ⟨i,rfl⟩)

private theorem low {g h p : ℝ[X]} (hp : p.natDegree ≤ 22) : p ∈ topSpace g h :=
  Submodule.mem_sup_left (Polynomial.mem_degreeLE.mpr (natDegree_le_iff_degree_le.mp hp))

def word (g h : ℝ[X]) (a b c d : ℕ) := X^a * (X^2)^b * g^c * h^d

private theorem word_bound {g h : ℝ[X]} (hg : g.natDegree ≤ 4) (hh : h.natDegree ≤ 8)
    (a b c d : ℕ) : (word g h a b c d).natDegree ≤ a+2*b+4*c+8*d := by
  have h1 := natDegree_mul_le (p:=((X:ℝ[X])^a)) (q:=(X^2)^b)
  have h2 := natDegree_mul_le (p:=((X:ℝ[X])^a*(X^2)^b)) (q:=g^c)
  have h3 := natDegree_mul_le (p:=((X:ℝ[X])^a*(X^2)^b*g^c)) (q:=h^d)
  have k := natDegree_pow_le (p:=g) (n:=c)
  have m := natDegree_pow_le (p:=h) (n:=d)
  have k' := Nat.mul_le_mul_left c hg
  have m' := Nat.mul_le_mul_left d hh
  have xb : (((X:ℝ[X])^2)^b).natDegree = 2*b := by rw [← pow_mul,natDegree_X_pow]
  rw [natDegree_X_pow,xb] at h1
  unfold word
  omega

theorem word_mem {g h : ℝ[X]} (hg : g.natDegree ≤ 4) (hh : h.natDegree ≤ 8)
    (diff : (g^2-h).natDegree ≤ 6) (a b c d : ℕ) (budget : a+b+c+d ≤ 4) :
    word g h a b c d ∈ topSpace g h := by
  by_cases small : a+2*b+4*c+8*d ≤ 22
  · exact low ((word_bound hg hh a b c d).trans small)
  have alternatives : (d=4 ∧ a=0 ∧ b=0 ∧ c=0) ∨
    (d=3 ∧ ((a=0 ∧ b=0 ∧ c=0) ∨ (a=1 ∧ b=0 ∧ c=0) ∨
      (a=0 ∧ b=1 ∧ c=0) ∨ (a=0 ∧ b=0 ∧ c=1))) ∨
    (d=2 ∧ a=0 ∧ b=0 ∧ c=2) := by omega
  rcases alternatives with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,hh'⟩|⟨rfl,rfl,rfl,rfl⟩
  · simpa only [word,pow_zero,one_mul] using! member g h 0
  · rcases hh' with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    · simpa only [word,pow_zero,one_mul] using! member g h 1
    · change word g h 1 0 0 3 ∈ _
      convert member g h 2 using 1
      change word g h 1 0 0 3 = h^3*X
      simp [word,mul_comm]
    · convert member g h 3 using 1
      change word g h 0 1 0 3 = h^3*X^2
      simp [word,mul_comm]
    · convert member g h 4 using 1
      change word g h 0 0 1 3 = h^3*g
      simp [word,mul_comm]
  · have hg' : (h^2*(g^2-h)).natDegree ≤ 22 := by
      have e := natDegree_mul_le (p:=h^2) (q:=g^2-h)
      have f := natDegree_pow_le (p:=h) (n:=2)
      omega
    have hs := (topSpace g h).add_mem (low hg') (member g h 1)
    convert hs using 1
    change word g h 0 0 2 2 = h^2*(g^2-h)+h^3
    simp only [word,pow_zero,one_mul]
    ring

/-- Covers all linear combinations of words of ordinary length at most four. -/
def quartic (g h : ℝ[X]) : Submodule ℝ ℝ[X] :=
  Submodule.span ℝ {p | ∃ a b c d, a+b+c+d ≤ 4 ∧ p=word g h a b c d}

theorem quartic_le {g h : ℝ[X]} (hg : g.natDegree ≤ 4) (hh : h.natDegree ≤ 8)
    (diff : (g^2-h).natDegree ≤ 6) : quartic g h ≤ topSpace g h := by
  apply Submodule.span_le.mpr
  rintro p ⟨a,b,c,d,bound,rfl⟩
  exact word_mem hg hh diff _ _ _ _ bound

def G {A : Type*} [CommRing A] (c : A) : A[X] := X^4 + C c*X^3
def H {A : Type*} [CommRing A] (c u v w : A) : A[X] :=
  (G c)^2+C u*X^6+C v*X^5+C w*X^3

def score {A : Type*} [CommRing A] (p : Fin 9 → A) : A[X] :=
  let g := G (p 0)
  let h := H (p 0) (p 1) (p 2) (p 3)
  C (p 4)*h^4 + C (p 5)*h^3 + C (p 6)*(h^3*X) +
    C (p 7)*(h^3*X^2) + C (p 8)*(h^3*g)

private theorem score_map {A B : Type*} [CommRing A] [CommRing B]
    (f : A→+*B) (p : Fin 9 → A) :
    (score p).map f = score (f ∘ p) := by simp [score,H,G]

private theorem basic_bounds (c u v w : ℝ) :
    (G c).natDegree ≤ 4 ∧ (H c u v w).natDegree ≤ 8 ∧
      ((G c)^2-H c u v w).natDegree ≤ 6 := by
  have hg : (G c).natDegree ≤ 4 := by
    unfold G
    compute_degree
  have h2 : ((G c)^2).natDegree ≤ 8 :=
    (natDegree_pow_le ..).trans (by omega)
  let q : ℝ[X] := C u*X^6+C v*X^5+C w*X^3
  have hq : q.natDegree ≤ 6 := by dsimp [q]; compute_degree
  have hh : H c u v w = (G c)^2+q := by unfold H q; ring
  rw [hh]
  refine ⟨hg,(natDegree_add_le ..).trans (max_le h2 (by omega)),?_⟩
  have e : G c^2-(G c^2+q) = -q := by ring
  simpa only [e,natDegree_neg] using hq

private theorem reproduce (c u v w : ℝ) {p : ℝ[X]} (hp : p ∈ quartic (G c) (H c u v w)) :
    ∃ pars : Fin 9 → ℝ, ∀ i : Fin 10, p.coeff (23+(i:ℕ))=(score pars).coeff (23+(i:ℕ)) := by
  obtain ⟨hg,hh,hd⟩ := basic_bounds c u v w
  have hs := quartic_le hg hh hd hp
  obtain ⟨lo,hlo,t,ht,ep⟩ := Submodule.mem_sup.mp hs
  obtain ⟨weights,el⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp ht
  let pars : Fin 9 → ℝ := ![c,u,v,w,weights 0,weights 1,weights 2,weights 3,weights 4]
  have sc : score pars = t := by
    rw [← el]
    simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
    change _ = weights 0 • (H c u v w)^4 + (weights 1 • (H c u v w)^3 +
      (weights 2 • ((H c u v w)^3*X) + (weights 3 • ((H c u v w)^3*X^2) +
        weights 4 • ((H c u v w)^3*G c))))
    simp only [score,smul_eq_C_mul,add_assoc]
    rfl
  refine ⟨pars,fun i=>?_⟩
  rw [sc,← ep,coeff_add]
  have nl : lo.natDegree≤22 := natDegree_le_iff_degree_le.mpr (Polynomial.mem_degreeLE.mp hlo)
  rw [coeff_eq_zero_of_natDegree_lt (by omega : lo.natDegree<23+(i:ℕ)),zero_add]

/-- A single nonzero polynomial in the ten top coefficients vanishes on
every quartic-prefix output, uniformly in the four prefix parameters. -/
theorem high_coefficient_relation :
    ∃ P : MvPolynomial (Fin 10) ℝ, P ≠ 0 ∧ ∀ c u v w : ℝ, ∀ p ∈ quartic (G c) (H c u v w),
      MvPolynomial.eval (fun i : Fin 10=> p.coeff (23+(i:ℕ))) P = 0 := by
  let src := score (MvPolynomial.X : Fin 9→MvPolynomial (Fin 9) ℝ)
  obtain ⟨P,hp,zero⟩ := Dimension.chart_relation (by decide : 9<10)
    (fun i : Fin 10=>src.coeff (23+(i:ℕ)))
  refine ⟨P,hp,?_⟩
  intro c u v w p h
  obtain ⟨pars,ev⟩ := reproduce c u v w h
  have e : src.map (MvPolynomial.eval pars) = score pars := by
    rw [show src.map _ = _ from score_map _ _]
    congr 1
    funext j
    simp [Function.comp_apply]
  have e' : (fun i : Fin 10=>p.coeff (23+(i:ℕ))) =
      fun i : Fin 10=>MvPolynomial.eval pars (src.coeff (23+(i:ℕ))) := by
    funext j
    rw [ev,←e,Polynomial.coeff_map]
  rw [e']
  exact zero pars

end
end MultiplicationBudget.HighStrip
