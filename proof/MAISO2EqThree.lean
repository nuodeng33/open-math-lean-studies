module

public import MAISO2Guess

@[expose] public section

/-! The paper's Equation (3), as an attained maximum, using the
same minimax D and the actual rational-query compatibility theorem. -/
open Set MeasureTheory Filter
open scoped BigOperators Classical Topology
namespace MAIS.O2.Scalar
noncomputable section
open MAIS.O2.Radius MAIS.O2.Sparse

variable {x y t a c δ B : ℝ}

variable {u v : Theta}

theorem pair_test (u v : Theta) (δ : ℝ) :
    D guess (two u v) ≤ δ ↔
    ∀ q ∈ stdSimplex ℝ (Fin 4), Shares (coord u) (coord v) (slope q) (shift q) δ := by
  letI := model_finite (two_small u v)
  letI : Fintype (Models (two u v)) := Fintype.ofFinite _
  letI : Nonempty (Models (two u v)) := ⟨⟨(),u,by simp [two]⟩⟩
  have hg := D_max guess (two_small u v) (two_active u v)
  constructor
  · intro h q hq
    have hD := (hg.2 ⟨(),q,hq,rfl⟩).trans h
    obtain ⟨a,_,_,hm,he⟩ := duality (mix (rows guess (two u v) ()) q)
    change atTask guess (two u v) () q ≤ δ at hD
    rw [task_eq,he] at hD
    obtain ⟨p,hp,hs⟩ := hm.1
    have hu : r (advantage guess () q () u) p ≤ δ :=
      (hs ⟨(),u,by simp [two]⟩ (Finset.mem_univ _)).trans hD
    have hv : r (advantage guess () q () v) p ≤ δ :=
      (hs ⟨(),v,by simp [two]⟩ (Finset.mem_univ _)).trans hD
    rw [one_regret] at hu hv
    exact ⟨p (),⟨hp.1 (),hp.2 ()⟩,hu,hv⟩
  · intro h
    obtain ⟨⟨⟩,q,hq,he⟩ := hg.1
    obtain ⟨p,hp,hu,hv⟩ := h q hq
    obtain ⟨a,_,_,hm,he'⟩ := duality (mix (rows guess (two u v) ()) q)
    rw [←he,task_eq,he']
    refine hm.2 ⟨fun _ => p,⟨fun _ => hp.1,fun _ => hp.2⟩,?_⟩
    rintro ⟨⟨⟩,x,hx⟩ _
    change r (advantage guess () q () x) (fun _ => p) ≤ δ
    rw [one_regret]
    rcases (show x = u ∨ x = v from by simpa [two] using hx) with rfl|rfl
    · exact hu
    · exact hv

theorem D_nonneg (u v : Theta) : 0 ≤ D guess (two u v) := by
  let q : Fin 4 → ℝ := ![1/2,0,0,1/2]
  have hq : q ∈ stdSimplex ℝ (Fin 4) := by
    constructor
    · intro i; fin_cases i <;> norm_num [q]
    · norm_num [q,Fin.sum_univ_succ]
  obtain ⟨p,_,h,_⟩ := (pair_test u v _).mp le_rfl q hq
  simpa [slope,shift,q,scalarRegret] using h

theorem pair_iff (huv : coord u ≤ coord v) (hd : 0 ≤ δ) :
    D guess (two u v) ≤ δ ↔ Fits (coord u) (coord v) δ := by
  rw [pair_test]
  constructor
  · intro h t ht
    obtain ⟨q,hq,hs,hc⟩ := threshold_task t
    exact critical huv hd ht (by rw [←hs,←hc]; exact h q hq)
  · exact fun hf _ hq => sharing huv hd hf (range_bound hq)

def harmonic (x y t : ℝ) := (t-x)*(y-t)/((y-x)*(1+|t|))

theorem equation3 (huv : coord u < coord v) :
    IsGreatest (harmonic (coord u) (coord v) '' Icc (coord u) (coord v))
      (D guess (two u v)) := by
  let x := coord u
  let y := coord v
  have hp : 0 < y-x := sub_pos.mpr huv
  have hc : Continuous (harmonic x y) := by
    unfold harmonic
    exact (by fun_prop : Continuous (fun t : ℝ => (t-x)*(y-t))).div
      (by fun_prop) (fun t => (show 0 < (y-x)*(1+|t|) by positivity).ne')
  obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr huv.le) hc.continuousOn
  have hn : 0 ≤ harmonic x y t :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr ht.2)) (by positivity)
  have he : D guess (two u v) = harmonic x y t := by
    apply le_antisymm
    · apply (pair_iff huv.le hn).mpr
      intro z hz
      exact (div_le_iff₀ (by positivity : 0 < (y-x)*(1+|z|))).mp (hm hz) |>.trans_eq
        (mul_assoc _ _ _).symm
    · have hf := (pair_iff huv.le (D_nonneg u v)).mp le_rfl t ht
      exact (div_le_iff₀ (by positivity : 0 < (y-x)*(1+|t|))).mpr (by rw [←mul_assoc]; exact hf)
  rw [he]
  exact ⟨⟨t,ht,rfl⟩,by rintro _ ⟨z,hz,rfl⟩; exact hm hz⟩

#print axioms pair_iff
#print axioms equation3

end
end MAIS.O2.Scalar
