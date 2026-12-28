module

public import MatrixCertificates.RationalSixCharts
import all MatrixCertificates.MultiplicationUpper

/-! The high-degree implication is valid at every positive gate budget:
beyond the penultimate doubling bound, a small parameter count on every
growing history supplies a single rational polynomial identity. The
specialization to six gates uses the checked PivotCount table. -/

public section

namespace MultiplicationBudget.RationalChart
open Polynomial MultiplicationBudget.Normal PivotCount
open MultiplicationBudget.Symbolic (New Out)
noncomputable section

private def vec (r : ℕ) (p : ℝ[X]) : Fin (r+1) → ℝ := fun i => p.coeff i
private abbrev Rel (r : ℕ) := MvPolynomial (Fin (r+1)) ℚ

private def Vanishes {α : Type} (bs : Basis α) (n r : ℕ) (q : Rel r) :=
  ∀ (u : α → ℝ) (V : Space ℝ) (p : ℝ[X]), V ≤ spanList (spec u bs) →
    Computes V n p → p.natDegree = r → evaluate (vec r p) q = 0

private theorem rational_relation {α : Type} [Fintype α] {r : ℕ}
    (small : Fintype.card α < r+1) (f : Fin (r+1) → Coeff α) :
    ∃ q : Rel r, q ≠ 0 ∧ ∀ u : α → ℝ, evaluate (fun i => evaluate u (f i)) q = 0 := by
  classical
  have dep : ¬ AlgebraicIndependent ℚ f := by
    intro h
    have hh := h.cardinalMk_le_trdeg
    simp at hh
    exact (not_le.mpr small) hh
  rw [algebraicIndependent_iff_injective_aeval] at dep
  unfold Function.Injective at dep
  push Not at dep
  obtain ⟨a,b,h,hab⟩ := dep
  refine ⟨a-b, sub_ne_zero.mpr hab, ?_⟩
  intro u
  have he : MvPolynomial.aeval f (a-b) = 0 := by rw [map_sub, h, sub_self]
  have ev := congrArg (MvPolynomial.aeval u) he
  rw [MvPolynomial.comp_aeval_apply, map_zero] at ev
  exact ev

-- Follow the contrapositive argument in MultiplicationUpper, keeping the
-- algebra of symbolic weights over ℚ and the vector of gate weights over ℝ.
private theorem recursive (B n : ℕ) : ∀ {α : Type} [Fintype α]
    (bs : Basis α) (ds : List ℕ) (r : ℕ) (_high : B < r)
    (_comp : ∀ u, Compatible (spec u bs) ds)
    (_cap : 2^n * ds.getLast?.getD 0 ≤ 2*B)
    (_prev : ∀ d ∈ ds, d ≤ B ∨ d=ds.getLast?.getD 0)
    (_budget : ∀ out k, Grows n ds (Fintype.card α) out k →
      out.getLast?.getD 0 = r → k + out.length < r + 1),
    ∃ q : Rel r, q≠0 ∧ Vanishes bs n r q := by
  classical
  induction n with
  | zero =>
    intro α _ bs ds r high comp cap prev budget
    have c := comp (fun _=>0)
    by_cases last : ds.getLast?.getD 0 = r
    · have sz := budget ds _ (.stop ..) last
      have length := c.length_eq
      rw [length_spec] at length
      have m : Fintype.card (Out α bs.length) < r+1 := by
        simp [Out]; omega
      obtain ⟨q,hq,hvan⟩ := rational_relation m (fun i=>(finalPoly bs).coeff (i:ℕ))
      refine ⟨q,hq,?_⟩
      intro u V p hV prog ep
      cases prog with
      | finish hp =>
        obtain ⟨w,hw⟩ := output_reproduces bs u p (hV hp)
        have e : vec r p = fun i : Fin (r+1)=>evaluate w ((finalPoly bs).coeff (i:ℕ)) := by
          funext i
          rw [← hw]
          simp [vec,Polynomial.coeff_map]
        rw [e]
        exact hvan w
    · refine ⟨1,one_ne_zero,?_⟩
      intro u V p hV prog ep
      cases prog with
      | finish hp =>
        have mem := (comp u).span_degree_mem (hV hp)
        rcases prev _ mem with h|h <;> omega
  | succ n ih =>
    intro α _ bs ds r high comp cap prev budget
    have c := comp (fun _=>0)
    have len := c.length_eq
    rw [length_spec] at len
    have half : 2^n*ds.getLast?.getD 0 ≤ B := by
      have eq : 2^(n+1)*ds.getLast?.getD 0 = 2*(2^n*ds.getLast?.getD 0) := by ring
      rw [eq] at cap; omega
    have max_small : ds.getLast?.getD 0 ≤ B := by
      have one : 1 ≤ 2^n := Nat.one_le_pow _ _ (by decide)
      exact (show ds.getLast?.getD 0 ≤ 2^n*ds.getLast?.getD 0 by
        simpa using Nat.mul_le_mul_right (ds.getLast?.getD 0) one).trans half
    let Ix := Fin (bs.length+1)
    have children (s : Ix × Ix) :
        ∃ q : Rel r, q ≠ 0 ∧ Vanishes (addGate bs s.1 s.2) n r q := by
      let i : ℕ := s.1
      let j : ℕ := s.2
      have hi : i≤bs.length := Nat.le_of_lt_succ s.1.isLt
      have hj : j≤bs.length := Nat.le_of_lt_succ s.2.isLt
      let d := PivotCount.deg ds ⟨i,j⟩
      by_cases grow : ds.getLast?.getD 0 < d
      · have di := c.lookup_le (by simpa only [length_spec] using hi)
        have dj := c.lookup_le (by simpa only [length_spec] using hj)
        have dz := c.lookup_zero
        have ip : 0 < i := by
          by_contra! hn
          have ez : i=0 := by omega
          have eg : d=ds[i]?.getD 0+ds[j]?.getD 0 := rfl
          rw [ez,dz,zero_add] at eg
          omega
        have jp : 0 < j := by
          by_contra! hn
          have ez : j=0 := by omega
          have eg : d=ds[i]?.getD 0+ds[j]?.getD 0 := rfl
          rw [ez,dz,add_zero] at eg
          omega
        apply ih (addGate bs i j) (ds++[d]) r high
        · intro u
          rw [spec_addGate]
          exact (comp _).product_compat (by simpa only [length_spec] using hi)
            (by simpa only [length_spec] using hj) _ _ grow
        · simp only [List.getLast?_append,List.getLast?_singleton]
          have dg : d ≤ 2*ds.getLast?.getD 0 := by
            change ds[i]?.getD 0+ds[j]?.getD 0 ≤ _
            omega
          calc 2^n*d ≤ 2^n*(2*ds.getLast?.getD 0) := Nat.mul_le_mul_left _ dg
               _ = 2^(n+1)*ds.getLast?.getD 0 := by ring
               _ ≤ 2*B := cap
        · intro d' hd'
          simp only [List.getLast?_append,List.getLast?_singleton]
          rcases List.mem_append.mp hd' with h|h
          · exact Or.inl ((c.mem_le_last h).trans max_small)
          · exact Or.inr (List.mem_singleton.mp h)
        · intro out k prog hout
          apply budget out k _ hout
          apply Upper.prepend ip jp (by omega) (by omega) grow
          convert prog using 1; simp [New,cost]
      · refine ⟨1,one_ne_zero,?_⟩
        intro u V p hV prog ep
        have bd := remaining_bound prog (ds.getLast?.getD 0) (by
          intro a ha
          have hv := hV ha
          rw [spec_addGate] at hv
          exact (comp _).product_span_bound (by simpa only [length_spec] using hi)
            (by simpa only [length_spec] using hj) _ _ (Nat.le_of_not_gt grow) hv)
        omega
    choose polys hne hvan using children
    refine ⟨∏ s, polys s,Finset.prod_ne_zero_iff.mpr (fun s _=>hne s),?_⟩
    intro u V p hV prog ep
    cases prog with
    | @gate _ _ _ f g hf hg rest =>
      obtain ⟨i,hi,a,b,xs,hx,he⟩ := repr_factor (hV hf)
      obtain ⟨j,hj,c',d,ys,hy,hg'⟩ := repr_factor (hV hg)
      have hb := include_product hi hj a b c' d xs ys he hg'
      obtain ⟨w,hw⟩ := gate_reproduces bs i j u xs ys hx hy
      rw [length_spec] at hi hj
      let s : Ix × Ix := (⟨i,Nat.lt_succ_of_le hi⟩,⟨j,Nat.lt_succ_of_le hj⟩)
      have hv := hvan s w (V ⊔ Submodule.span ℝ {f*g}) p (by
        change _ ≤ spanList (spec w (addGate bs i j))
        rw [hw]
        exact (sup_le_sup_right hV _).trans hb) rest ep
      rw [map_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ s) hv


/-- Real coefficient outputs at the specified budget, allowing every
intermediate degree and every cancellation. -/
@[expose] def outputs (m r : ℕ) : Set (Fin (r+1) → ℝ) :=
  {v | ∃ p : ℝ[X], ∃ n ≤ m, Computes (inputs ℝ) n p ∧
    p.natDegree = r ∧ ∀ i : Fin (r+1), v i = p.coeff i}

/-- A high degree admitting too few free parameters on each increasing
path is obstructed by a nonzero polynomial with *rational* coefficients. -/
theorem high_obstruction {m r : ℕ} (hr : 2^m < r)
    (small : ∀ ds k, Grows (m+1) [0,1] 0 ds k → ds.getLast?.getD 0 = r →
      k + ds.length < r + 1) :
    ∃ q : MvPolynomial (Fin (r+1)) ℚ, q ≠ 0 ∧
      ∀ v ∈ outputs (m+1) r, MvPolynomial.aeval v q = 0 := by
  let bs : Basis Empty := [Polynomial.X]
  have init (u : Empty → ℝ) : spec u bs = [Polynomial.X] := by simp [spec, bs]
  obtain ⟨q, hq, hvan⟩ := recursive (2^m) (m+1) bs [0,1] r hr
    (fun u => by rw [init]; exact compatible_start)
    (by simp [pow_succ, Nat.mul_comm])
    (by
      have h : 1 ≤ 2^m := Nat.one_le_pow _ _ (by decide)
      intro d hd
      simp at hd
      exact Or.inl (by omega))
    (by simpa using small)
  refine ⟨q, hq, ?_⟩
  rintro v ⟨p, n, hn, prog, ep, eqv⟩
  have ev : v = vec r p := funext eqv
  rw [ev]
  by_cases eq : n = m+1
  · subst n
    exact hvan (fun _ => 0) _ _ (by rw [init]; exact inputs_le) prog ep
  · have dif := remaining_bound prog 1 (fun v hv => by
      have h := Normal.compatible_start.span_degree_le (inputs_le hv)
      simpa using h)
    have hp : 2^n ≤ (2 : ℕ)^m := Nat.pow_le_pow_right (by decide) (by omega)
    omega

theorem six_obstruction (r : ℕ) (hr : 32 < r) :
    ∃ q : MvPolynomial (Fin (r+1)) ℚ, q ≠ 0 ∧
      ∀ v ∈ Upper.coefficientOutputs r, MvPolynomial.aeval v q = 0 :=
  high_obstruction (m := 5) hr (by
    intro ds k run last
    have h := six_parameter_bound run (by omega)
    rwa [last] at h)

end
end MultiplicationBudget.RationalChart
