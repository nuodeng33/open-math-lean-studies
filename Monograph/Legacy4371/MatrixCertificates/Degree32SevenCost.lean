module

public import MatrixCertificates.MultiplicationHole
public import MatrixCertificates.Degree31Result

@[expose] public section

/-! Seven products cover every real degree-32 polynomial. Consequently an
open hole for six products is precisely an open set of exact cost seven. -/
namespace MultiplicationBudget
open Polynomial
noncomputable section

private def squareInputs : Space ℝ := inputs ℝ ⊔ Submodule.span ℝ {(X:ℝ[X])*X}

private theorem squareInputs_mem (p : ℝ[X]) (hp : p.natDegree≤2) : p∈squareInputs := by
  have one : (1:ℝ[X]) ∈ squareInputs := Submodule.mem_sup_left (Submodule.subset_span (by simp))
  have xx : (X:ℝ[X]) ∈ squareInputs := Submodule.mem_sup_left (Submodule.subset_span (by simp))
  have sqr : (X:ℝ[X])*X ∈ squareInputs := Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  have eq := p.as_sum_range_C_mul_X_pow' (show p.natDegree<3 by omega)
  rw [eq]
  simpa [Finset.sum_range_succ,smul_eq_C_mul,sq] using squareInputs.add_mem
    (squareInputs.add_mem (squareInputs.smul_mem (p.coeff 0) one) (squareInputs.smul_mem (p.coeff 1) xx))
    (squareInputs.smul_mem (p.coeff 2) sqr)

/-- Starting any positive-length program with X² preserves its output space:
the original first product of two affine inputs already lies in span(1,X,X²). -/
private theorem after_square {q : ℝ[X]} {n : ℕ} (prog : Computes (inputs ℝ) (n+1) q) :
    Computes squareInputs n q := by
  cases prog with
  | @gate _ _ _ f g hf hg rest =>
    have deg : (f*g).natDegree≤2 := natDegree_mul_le.trans (by
      have := inputs_degree_le_one f hf; have := inputs_degree_le_one g hg; omega)
    have inc : inputs ℝ ⊔ Submodule.span ℝ {f*g} ≤ squareInputs :=
      sup_le le_sup_left (Submodule.span_le.mpr (by
        rintro _ (rfl : _=f*g); exact squareInputs_mem _ deg))
    exact rest.linearImage (AlgHom.id ℝ ℝ[X]) squareInputs (fun _ h=>inc h)

theorem seven_products_cover_degree_thirty_two (p : ℝ[X]) (hp : p.natDegree=32) :
    Computes (inputs ℝ) 7 p := by
  let q := p.divX.divX
  have deg : q.natDegree=30 := by
    simp only [q,natDegree_divX_eq_natDegree_tsub_one,hp]
  have part : Computes squareInputs 5 q := after_square (six_products_cover_degree_thirty q deg)
  have sqr : (X:ℝ[X])*X ∈ squareInputs := Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  let low := C (p.divX.coeff 0)*X+C (p.coeff 0)
  have correction : low∈squareInputs := squareInputs_mem _ (by dsimp [low]; compute_degree!)
  have finish := (part.append_mul_input sqr).add_original correction
  have eq : q*(X*X)+low=p := by
    calc _ = (p.divX.divX*X+C (p.divX.coeff 0))*X+C (p.coeff 0) := by dsimp only [q,low]; ring
         _ = p := by rw [divX_mul_X_add,divX_mul_X_add]
  rw [eq] at finish
  have hx : (X:ℝ[X])∈inputs ℝ := Submodule.subset_span (by simp)
  exact .gate hx hx finish

namespace Degree32Cost

/-- All coordinates are prescribed and the polynomial has exact minimum
multiplication cost seven. -/
def sevenTargets : Set (Fin 33→ℝ) :=
  {v | ∃ p : ℝ[X], p.natDegree=32 ∧ (∀ i : Fin 33, v i=p.coeff i) ∧
    Computes (inputs ℝ) 7 p ∧ ∀ n, Computes (inputs ℝ) n p → 7≤n}

theorem seven_iff (v : Fin 33→ℝ) :
    v∈sevenTargets ↔ v (Fin.last 32)≠0 ∧ v∉Upper.coefficientOutputs 32 := by
  constructor
  · rintro ⟨p,degree,coords,_,minimum⟩
    have nz : p≠0 := by intro eq; simp [eq] at degree
    refine ⟨?_,?_⟩
    · rw [coords]; change p.coeff 32≠0
      rw [←degree,coeff_natDegree]; exact leadingCoeff_ne_zero.mpr nz
    · rintro ⟨q,n,hn,prog,dq,entries⟩
      have eq : p=q := by
        ext i
        by_cases h : i<33
        · exact (coords ⟨i,h⟩).symm.trans (entries ⟨i,h⟩)
        · rw [coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < i),
              coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < i)]
      have := minimum n (eq ▸ prog)
      omega
  · rintro ⟨lead,out⟩
    let p := Degree30.readPoly (List.ofFn v)
    have entries (i : Fin 33) : p.coeff i=v i := by
      change (Degree30.readPoly (List.ofFn v)).coeff i=_
      rw [Degree30.read_coeff,List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact i.isLt)]
      simp only [Option.getD_some,List.getElem_ofFn]
    have dp : p.natDegree=32 := by
      apply Nat.le_antisymm
      · apply natDegree_le_iff_coeff_eq_zero.mpr
        intro i hi
        change (Degree30.readPoly (List.ofFn v)).coeff i=0
        rw [Degree30.read_coeff,List.getElem?_eq_none (by rw [List.length_ofFn]; omega)]; rfl
      · exact le_natDegree_of_ne_zero ((entries (Fin.last 32)) ▸ lead)
    refine ⟨p,dp,fun i=>(entries i).symm,seven_products_cover_degree_thirty_two _ dp,?_⟩
    intro n prog
    by_contra! lt
    exact out ⟨p,n,by omega,prog,dp,fun i=>(entries i).symm⟩

/-- An entire open region of minimum-seven targets is necessary and
sufficient for the value 30 in the real same-degree problem. -/
theorem dSix_eq_30_iff_open_minimum_seven :
    dSix=30 ↔ ∃ U : Set (Fin 33→ℝ), IsOpen U ∧ U.Nonempty ∧ U⊆sevenTargets := by
  constructor
  · intro h
    obtain ⟨v,r,leading,pos,separate⟩ := dSix_eq_thirty_iff_rational_hole.mp h
    let center (i : Fin 33) : ℝ := v i
    let U := Metric.ball center (r:ℝ) ∩ {w : Fin 33→ℝ | w (Fin.last 32)≠0}
    have hr : 0<(r:ℝ) := by exact_mod_cast pos
    have top : center (Fin.last 32)≠0 := by dsimp only [center]; exact_mod_cast leading
    refine ⟨U,Metric.isOpen_ball.inter (isOpen_ne_fun (continuous_apply _) continuous_const),
      ⟨center,Metric.mem_ball_self hr,top⟩,?_⟩
    intro w hw
    obtain ⟨ball,nonzero⟩ := hw
    apply (seven_iff w).mpr
    refine ⟨nonzero,fun mem=>?_⟩
    obtain ⟨i,far⟩ := separate w mem
    have near := (dist_pi_lt_iff hr).mp (Metric.mem_ball.mp ball) i
    rw [Real.dist_eq,abs_sub_comm] at near
    exact (not_lt_of_ge far) near
  · rintro ⟨U,opn,⟨v,hv⟩,cost⟩
    rcases dSix_eq_thirty_or_thirty_two with h|h
    · exact h
    · have lead := ((seven_iff v).mp (cost hv)).1
      have dense := dSix_eq_thirty_two_iff.mp h v lead
      obtain ⟨w,hw,mem⟩ := (mem_closure_iff.mp dense) U opn hv
      exact False.elim (((seven_iff w).mp (cost hw)).2 mem)

end Degree32Cost
#print axioms seven_products_cover_degree_thirty_two
#print axioms Degree32Cost.dSix_eq_30_iff_open_minimum_seven
end
end MultiplicationBudget
