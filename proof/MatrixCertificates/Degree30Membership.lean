module

public import MatrixCertificates.MultiplicationScaling
public import MatrixCertificates.MultiplicationThirty

@[expose] public section

namespace MultiplicationBudget.Degree30
open Polynomial

noncomputable def readPoly : List ℝ → ℝ[X]
  | [] => 0
  | c::cs => C c + X * readPoly cs

theorem read_add (a b : List ℝ) : readPoly (padd a b) = readPoly a + readPoly b := by
  induction a generalizing b with
  | nil => simp [padd, readPoly]
  | cons a l ih => cases b <;> simp [padd, readPoly, ih]; ring

theorem read_scale (c : ℝ) (a : List ℝ) : readPoly (pscale c a) = c • readPoly a := by
  rw [smul_eq_C_mul]
  induction a with
  | nil => simp [pscale, readPoly]
  | cons a l ih =>
    change C (c*a) + X * readPoly (pscale c l) = C c * (C a + X * readPoly l)
    rw [ih, map_mul]
    ring

theorem read_mul (a b : List ℝ) : readPoly (pmul a b) = readPoly a * readPoly b := by
  induction a with
  | nil => simp [pmul, readPoly]
  | cons a l ih =>
    rw [pmul, read_add, read_scale]
    simp [readPoly, ih, smul_eq_C_mul]
    ring

theorem read_coeff (a : List ℝ) (i : ℕ) : (readPoly a).coeff i = a[i]?.getD 0 := by
  induction a generalizing i with
  | nil => simp [readPoly]
  | cons a l ih => cases i <;> simp [readPoly, coeff_X_mul, ih]

private theorem useProduct {V : Space ℝ} {a b p : ℝ[X]} {n : ℕ}
    (ha : a ∈ V) (hb : b ∈ V)
    (after : ∀ W : Space ℝ, V ≤ W → a*b ∈ W → Computes W n p) :
    Computes V (n+1) p :=
  .gate ha hb (after _ le_sup_left (Submodule.mem_sup_right
    (Submodule.subset_span (Set.mem_singleton _))))

local macro "avail" : tactic => `(tactic|
  repeat' first | assumption | apply Submodule.add_mem | apply Submodule.smul_mem)

set_option maxHeartbeats 500000 in
set_option maxRecDepth 4000 in
theorem chart_computes (p : Fin 35 → ℝ) : Computes (inputs ℝ) 6 (readPoly (chartList p)) := by
  let q2 : ℝ[X] := ((X : ℝ[X])) * ((X : ℝ[X]))
  let q4 : ℝ[X] := (q2 + p 0 • (X : ℝ[X])) * (q2 + p 1 • (X : ℝ[X]))
  let q8 : ℝ[X] := (q4 + p 2 • (X : ℝ[X]) + p 3 • q2) * (q4 + p 4 • (X : ℝ[X]) + p 5 • q2)
  let q10 : ℝ[X] := (q2 + p 6 • (X : ℝ[X])) * (q8 + p 7 • (X : ℝ[X]) + p 8 • q2 + p 9 • q4)
  let q20 : ℝ[X] := (q10 + p 10 • (X : ℝ[X]) + p 11 • q2 + p 12 • q4 + p 13 • q8) * (q10 + p 14 • (X : ℝ[X]) + p 15 • q2 + p 16 • q4 + p 17 • q8)
  let q30 : ℝ[X] := (q10 + p 18 • (X : ℝ[X]) + p 19 • q2 + p 20 • q4 + p 21 • q8) * (q20 + p 22 • (X : ℝ[X]) + p 23 • q2 + p 24 • q4 + p 25 • q8 + p 26 • q10)
  have output : readPoly (chartList p) = p 27 • (1 : ℝ[X]) + p 28 • (X : ℝ[X]) + p 29 • q2 + p 30 • q4 + p 31 • q8 + p 32 • q10 + p 33 • q20 + p 34 • q30 := by
    simp only [chartList, read_add, read_mul, read_scale, readPoly, C_0, C_1, mul_zero,
      add_zero, mul_one, zero_add]
    rfl
  rw [output]
  have mem0_0 : (1 : ℝ[X]) ∈ inputs ℝ := Submodule.subset_span (by simp)
  have mem0_1 : (X : ℝ[X]) ∈ inputs ℝ := Submodule.subset_span (by simp)
  apply useProduct (a := (X : ℝ[X])) (b := (X : ℝ[X])) (by avail) (by avail)
  intro W1 inc1 held1
  change q2 ∈ W1 at held1
  have mem1_0 : (1 : ℝ[X]) ∈ W1 := inc1 mem0_0
  have mem1_1 : (X : ℝ[X]) ∈ W1 := inc1 mem0_1
  apply useProduct (a := q2 + p 0 • (X : ℝ[X])) (b := q2 + p 1 • (X : ℝ[X])) (by avail) (by avail)
  intro W2 inc2 held2
  change q4 ∈ W2 at held2
  have mem2_0 : (1 : ℝ[X]) ∈ W2 := inc2 mem1_0
  have mem2_1 : (X : ℝ[X]) ∈ W2 := inc2 mem1_1
  have mem2_2 : q2 ∈ W2 := inc2 held1
  apply useProduct (a := q4 + p 2 • (X : ℝ[X]) + p 3 • q2) (b := q4 + p 4 • (X : ℝ[X]) + p 5 • q2) (by avail) (by avail)
  intro W3 inc3 held3
  change q8 ∈ W3 at held3
  have mem3_0 : (1 : ℝ[X]) ∈ W3 := inc3 mem2_0
  have mem3_1 : (X : ℝ[X]) ∈ W3 := inc3 mem2_1
  have mem3_2 : q2 ∈ W3 := inc3 mem2_2
  have mem3_3 : q4 ∈ W3 := inc3 held2
  apply useProduct (a := q2 + p 6 • (X : ℝ[X])) (b := q8 + p 7 • (X : ℝ[X]) + p 8 • q2 + p 9 • q4) (by avail) (by avail)
  intro W4 inc4 held4
  change q10 ∈ W4 at held4
  have mem4_0 : (1 : ℝ[X]) ∈ W4 := inc4 mem3_0
  have mem4_1 : (X : ℝ[X]) ∈ W4 := inc4 mem3_1
  have mem4_2 : q2 ∈ W4 := inc4 mem3_2
  have mem4_3 : q4 ∈ W4 := inc4 mem3_3
  have mem4_4 : q8 ∈ W4 := inc4 held3
  apply useProduct (a := q10 + p 10 • (X : ℝ[X]) + p 11 • q2 + p 12 • q4 + p 13 • q8) (b := q10 + p 14 • (X : ℝ[X]) + p 15 • q2 + p 16 • q4 + p 17 • q8) (by avail) (by avail)
  intro W5 inc5 held5
  change q20 ∈ W5 at held5
  have mem5_0 : (1 : ℝ[X]) ∈ W5 := inc5 mem4_0
  have mem5_1 : (X : ℝ[X]) ∈ W5 := inc5 mem4_1
  have mem5_2 : q2 ∈ W5 := inc5 mem4_2
  have mem5_3 : q4 ∈ W5 := inc5 mem4_3
  have mem5_4 : q8 ∈ W5 := inc5 mem4_4
  have mem5_5 : q10 ∈ W5 := inc5 held4
  apply useProduct (a := q10 + p 18 • (X : ℝ[X]) + p 19 • q2 + p 20 • q4 + p 21 • q8) (b := q20 + p 22 • (X : ℝ[X]) + p 23 • q2 + p 24 • q4 + p 25 • q8 + p 26 • q10) (by avail) (by avail)
  intro W6 inc6 held6
  change q30 ∈ W6 at held6
  have mem6_0 : (1 : ℝ[X]) ∈ W6 := inc6 mem5_0
  have mem6_1 : (X : ℝ[X]) ∈ W6 := inc6 mem5_1
  have mem6_2 : q2 ∈ W6 := inc6 mem5_2
  have mem6_3 : q4 ∈ W6 := inc6 mem5_3
  have mem6_4 : q8 ∈ W6 := inc6 mem5_4
  have mem6_5 : q10 ∈ W6 := inc6 mem5_5
  have mem6_6 : q20 ∈ W6 := inc6 held5
  exact .finish (by avail)

private theorem padd_length (a b : List ℝ) : (padd a b).length = max a.length b.length := by
  induction a generalizing b with
  | nil => simp [padd]
  | cons a l ih =>
    cases b with
    | nil => simp [padd]
    | cons b t => simp [padd, ih]

private def conLen : ℕ → ℕ → ℕ
  | 0, _ => 0
  | a+1, b => max b (conLen a b + 1)

private theorem pmul_length (a b : List ℝ) : (pmul a b).length = conLen a.length b.length := by
  induction a with
  | nil => rfl
  | cons a l ih => simp [pmul, padd_length, pscale, ih, conLen]

theorem chart_length (p : Fin 35 → ℝ) : (chartList p).length = 31 := by
  simp only [chartList, padd_length, pmul_length, pscale, List.length_map,
    List.length_cons, List.length_nil]
  decide

theorem chart_matches {p : Fin 35 → ℝ} {f : ℝ[X]} (hd : f.natDegree ≤ 30)
    (h : ∀ i : Fin 31, chart p i = f.coeff i.val) : readPoly (chartList p) = f := by
  ext i
  rw [read_coeff]
  by_cases hi : i < 31
  · exact h ⟨i,hi⟩
  · have hn : (chartList p).length ≤ i := by rw [chart_length]; omega
    simp [List.getElem?_eq_none hn, coeff_eq_zero_of_natDegree_lt (p := f) (by omega : f.natDegree < i)]

#print axioms chart_computes
end MultiplicationBudget.Degree30
