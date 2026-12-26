module

public import MatrixCertificates.MultiplicationSymbolicCharts
public import MatrixCertificates.MultiplicationUpperDegrees

@[expose] public section

/-! Upper bound for exact-degree real Euclidean closure with six products. -/
namespace MultiplicationBudget.Upper
open Polynomial MultiplicationBudget.Normal Symbolic PivotCount
noncomputable section

private def vec (r : ℕ) (p : ℝ[X]) : Fin (r+1) → ℝ := fun i=>p.coeff i
private abbrev Rel (r : ℕ) := MvPolynomial (Fin (r+1)) ℝ

private def Vanishes {α : Type} (bs : Symbolic.Basis α) (n r : ℕ) (q : Rel r) :=
  ∀ (u : α→ℝ) (V : Space ℝ) (p : ℝ[X]), V ≤ spanList (spec u bs) →
    Computes V n p → p.natDegree=r → MvPolynomial.eval (vec r p) q=0

private theorem relation' {α : Type} [Fintype α] {r : ℕ}
    (small : Fintype.card α < r+1) (f : Fin (r+1)→Coeff α) :
    ∃ q : Rel r, q≠0 ∧ ∀ u : α→ℝ,
      MvPolynomial.eval (fun i=>MvPolynomial.eval u (f i)) q=0 := by
  classical
  let e := Fintype.equivFin α
  obtain ⟨q,hq,rel⟩ := Dimension.chart_relation small (fun i=>MvPolynomial.rename e (f i))
  refine ⟨q,hq,fun u=>?_⟩
  simpa only [MvPolynomial.eval_rename,Function.comp_def,Equiv.symm_apply_apply] using rel (u ∘ e.symm)

private theorem prepend {n c k i j : ℕ} {ds out : List ℕ}
    (hi : 0 < i) (hj : 0 < j) (hi' : i < ds.length) (hj' : j < ds.length)
    (grow : ds.getLast?.getD 0 < PivotCount.deg ds ⟨i,j⟩)
    (h : Grows n (ds ++ [PivotCount.deg ds ⟨i,j⟩]) (c+cost ⟨i,j⟩) out k) :
    Grows (n+1) ds c out k := by
  by_cases ord : i≤j
  · exact .step ⟨i,j⟩ ⟨hi,ord,hj',grow⟩ h
  · have eg : PivotCount.deg ds ⟨j,i⟩ = PivotCount.deg ds ⟨i,j⟩ := Nat.add_comm _ _
    have ec : cost ⟨j,i⟩ = cost ⟨i,j⟩ := Nat.add_comm _ _
    apply Grows.step ⟨j,i⟩ ⟨hj,(Nat.lt_of_not_ge ord).le,hi',eg.symm ▸ grow⟩
    simpa only [eg,ec] using h

private theorem recursive (n : ℕ) : ∀ {α : Type} [Fintype α]
    (bs : Symbolic.Basis α) (ds : List ℕ) (r : ℕ) (_high : 32 < r)
    (_comp : ∀ u, Compatible (spec u bs) ds)
    (_cap : 2^n * ds.getLast?.getD 0 ≤ 64)
    (_prev : ∀ d ∈ ds, d ≤ 32 ∨ d=ds.getLast?.getD 0)
    (_budget : ∀ out k, Grows n ds (Fintype.card α) out k →
      32<out.getLast?.getD 0 → k+out.length < out.getLast?.getD 0+1),
    ∃ q : Rel r, q≠0 ∧ Vanishes bs n r q := by
  classical
  induction n with
  | zero =>
    intro α _ bs ds r high comp cap prev budget
    have c := comp (fun _=>0)
    by_cases last : ds.getLast?.getD 0 = r
    · have sz := budget ds _ (.stop ..) (last ▸ high)
      have length := c.length_eq
      rw [length_spec] at length
      have m : Fintype.card (Out α bs.length) < r+1 := by
        simp [Out]; omega
      obtain ⟨q,hq,hvan⟩ := relation' m (fun i=>(finalPoly bs).coeff (i:ℕ))
      refine ⟨q,hq,?_⟩
      intro u V p hV prog ep
      cases prog with
      | finish hp =>
        obtain ⟨w,hw⟩ := output_reproduces bs u p (hV hp)
        have e : vec r p = fun i : Fin (r+1)=>MvPolynomial.eval w ((finalPoly bs).coeff (i:ℕ)) := by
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
    have half : 2^n*ds.getLast?.getD 0 ≤ 32 := by
      have eq : 2^(n+1)*ds.getLast?.getD 0 = 2*(2^n*ds.getLast?.getD 0) := by ring
      rw [eq] at cap; omega
    have max_small : ds.getLast?.getD 0 ≤ 32 := by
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
               _ ≤ 64 := cap
        · intro d' hd'
          simp only [List.getLast?_append,List.getLast?_singleton]
          rcases List.mem_append.mp hd' with h|h
          · exact Or.inl ((c.mem_le_last h).trans max_small)
          · exact Or.inr (List.mem_singleton.mp h)
        · intro out k prog hout
          apply budget out k _ hout
          apply prepend ip jp (by omega) (by omega) grow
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

/-- All exact-degree outputs, expressed in their usual finite real
coefficient space. Subleading coefficients beyond r are zero by definition. -/
def coefficientOutputs (r : ℕ) : Set (Fin (r+1) → ℝ) :=
  {v | ∃ p : ℝ[X], ∃ n ≤ 6, Computes (inputs ℝ) n p ∧
    p.natDegree=r ∧ ∀ i : Fin (r+1), v i = p.coeff i}

theorem nonzero_relation_above_32 (r : ℕ) (hr : 32<r) :
    ∃ q : MvPolynomial (Fin (r+1)) ℝ, q≠0 ∧
      ∀ v ∈ coefficientOutputs r, MvPolynomial.eval v q=0 := by
  let bs : Basis Empty := [Polynomial.X]
  have init (u : Empty → ℝ) : spec u bs = [Polynomial.X] := by simp [spec,bs]
  obtain ⟨q,hq,hvan⟩ := recursive 6 bs [0,1] r hr
    (fun u=>by rw [init]; exact compatible_start) (by decide)
    (by intro d hd; simp at hd ⊢; omega)
    (by intro ds k h hi; exact six_parameter_bound (by simpa using h) hi)
  refine ⟨q,hq,?_⟩
  rintro v ⟨p,n,nle,prog,ep,eqv⟩
  have ev : v=vec r p := funext eqv
  rw [ev]
  by_cases eq : n=6
  · subst n
    exact hvan (fun _=>0) _ _ (by rw [init];exact inputs_le) prog ep
  · have le5 : n ≤ 5 := by omega
    have dif := remaining_bound prog 1 (fun v hv=>by
      have h := Normal.compatible_start.span_degree_le (inputs_le hv)
      simpa using h)
    have hp : 2^n ≤ (32:ℕ) := by
      calc 2^n ≤ 2^5 := Nat.pow_le_pow_right (by decide) le5
           _ = _ := rfl
    omega

theorem fails_same_degree_density (r : ℕ) (hr : 32<r) :
    ∃ v : Fin (r+1) → ℝ, v (Fin.last r) ≠ 0 ∧ v ∉ closure (coefficientOutputs r) := by
  obtain ⟨q,hq,hvan⟩ := nonzero_relation_above_32 r hr
  let h := MvPolynomial.X (Fin.last r)*q
  have hn : h ≠ 0 := mul_ne_zero (MvPolynomial.X_ne_zero _) hq
  have cl : closure (coefficientOutputs r) ⊆ {v | MvPolynomial.eval v q=0} :=
    closure_minimal hvan (isClosed_eq (MvPolynomial.continuous_eval _) continuous_const)
  by_contra! deny
  apply hn
  apply MvPolynomial.funext
  intro v
  simp only [h,map_zero,map_mul,MvPolynomial.eval_X]
  by_cases lead : v (Fin.last r)=0
  · simp [lead]
  · exact mul_eq_zero_of_right _ (cl (deny v lead))

end
end MultiplicationBudget.Upper
