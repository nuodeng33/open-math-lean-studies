module

public import MAISO2Dual

@[expose] public section

/-! Theorem 1: a simultaneous sparse profile mixture and sparse sublist.
The advantage array is unconstrained: no realizability or sign assumption
is needed for this finite-dimensional statement. -/
open Set
open scoped BigOperators Classical
namespace MAIS.O2.Sparse
noncomputable section
variable {I W P : Type} [Fintype I] [Fintype W] [Fintype P]

/-- I models, P intervention profiles, W observation outcomes. -/
def mix (D : I → P → W → ℝ) (q : P → ℝ) (i : I) (w : W) :=
  ∑ j, q j * D i j w

def col (D : I → P → W → ℝ) (a : I → ℝ) (j : P) (w : W) :=
  ∑ i, a i * D i j w

def bill (D : I → P → W → ℝ) (a : I → ℝ) (h : I → W → ℝ) (j : P) :=
  ∑ i, a i * ∑ w, h i w * D i j w

omit [Fintype W] in
theorem barycenter (D : I → P → W → ℝ) (a : I → ℝ) (q : P → ℝ) (w : W) :
    avg (mix D q) a w = ∑ j, q j * col D a j w := by
  simp only [avg,mix,col,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_left_comm (q _) (a _)]

theorem bill_swap (D : I → P → W → ℝ) (a : I → ℝ) (q : P → ℝ) (h : I → W → ℝ) :
    (∑ j, q j * bill D a h j) = ∑ i, a i * ∑ w, h i w * mix D q i w := by
  simp only [bill,mix,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  simp only [mul_left_comm (q _) (a _),mul_left_comm (q _) (h _ _)]

theorem sparse_mix (D : I → P → W → ℝ) {a : I → ℝ} (ha : a ∈ stdSimplex ℝ I)
    {q : P → ℝ} (hq : q ∈ stdSimplex ℝ P) :
    ∃ p ∈ stdSimplex ℝ P, (supp p).card ≤ Fintype.card W + 1 ∧
      dual (mix D q) a ≤ dual (mix D p) a := by
  let h := fun i => best (mix D q i)
  obtain ⟨p,hp,hk,hv,hl⟩ := compress (col D a) (bill D a h) hq
  have he : avg (mix D p) a = avg (mix D q) a := by
    ext w
    rw [barycenter,barycenter,hv]
  refine ⟨p,hp,hk,?_⟩
  unfold dual
  rw [he]
  apply sub_le_sub_right
  calc
    _ = ∑ j, q j * bill D a h j := by
      rw [bill_swap]; simp only [h,base_best]
    _ ≤ ∑ j, p j * bill D a h j := hl
    _ ≤ _ := by
      rw [bill_swap]
      exact Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (base_upper (mix D p i) (best_mem (mix D q i))) (ha.1 i)

theorem sparse_models (d : I → W → ℝ) {a : I → ℝ} (ha : a ∈ stdSimplex ℝ I) :
    ∃ b ∈ stdSimplex ℝ I, (supp b).card ≤ Fintype.card W + 1 ∧ dual d a ≤ dual d b := by
  obtain ⟨b,hb,hk,hv,hl⟩ := compress d (fun i => base (d i)) ha
  have he : avg d b = avg d a := funext hv
  refine ⟨b,hb,hk,?_⟩
  unfold dual
  rw [he]
  exact sub_le_sub_right hl _

theorem theorem1 [Nonempty I] [Nonempty P] (D : I → P → W → ℝ) :
    ∃ q ∈ stdSimplex ℝ P, (supp q).card ≤ Fintype.card W + 1 ∧
      IsMaxOn (fun p => J (mix D p) Finset.univ) (stdSimplex ℝ P) q ∧
      ∃ S : Finset I, S.Nonempty ∧ S.card ≤ Fintype.card W + 1 ∧
        J (mix D q) S = J (mix D q) Finset.univ ∧
        IsLeast (levels (mix D q) S) (J (mix D q) Finset.univ) := by
  obtain ⟨i⟩ : Nonempty I := inferInstance
  obtain ⟨j⟩ : Nonempty P := inferInstance
  let F := fun x : (P → ℝ) × (I → ℝ) => dual (mix D x.1) x.2
  have hc : Continuous F := by unfold F dual mix base avg; fun_prop
  obtain ⟨⟨z,a⟩,⟨hz,ha⟩,hmax⟩ := ((isCompact_stdSimplex ℝ P).prod
    (isCompact_stdSimplex ℝ I)).exists_isMaxOn
      ⟨(_, _),single_mem_stdSimplex ℝ j,single_mem_stdSimplex ℝ i⟩ hc.continuousOn
  obtain ⟨q,hq,hqk,hq'⟩ := sparse_mix D ha hz
  obtain ⟨b,hb,hbk,hb'⟩ := sparse_models (mix D q) ha
  let V := dual (mix D q) b
  have hu (p : P → ℝ) (hp : p ∈ stdSimplex ℝ P) : V ∈ levels (mix D p) Finset.univ := by
    apply strong
    intro c hcp
    exact (show F (p,c) ≤ F (z,a) from hmax ⟨hp,hcp⟩).trans (hq'.trans hb')
  have hfull : IsLeast (levels (mix D q) Finset.univ) V :=
    ⟨hu q hq,fun _ ht => weak hb (Finset.subset_univ _) ht⟩
  have hsub : IsLeast (levels (mix D q) (supp b)) V := by
    obtain ⟨p,hp,h⟩ := hu q hq
    exact ⟨⟨p,hp,fun k _ => h k (Finset.mem_univ _)⟩,fun _ ht => weak hb (by rfl) ht⟩
  have hn : (supp b).Nonempty := by
    by_contra h
    have he (i : I) : b i = 0 :=
      le_antisymm (not_lt.mp fun h' => h ⟨i,mem_supp.mpr h'⟩) (hb.1 i)
    have hh := hb.2
    simp [he] at hh
  have hv : J (mix D q) Finset.univ = V := hfull.csInf_eq
  refine ⟨q,hq,hqk,?_,supp b,hn,hbk,hsub.csInf_eq.trans hv.symm,by rw [hv]; exact hsub⟩
  intro p hp
  obtain ⟨c,_,_,hmin,hc'⟩ := duality (mix D p)
  change J (mix D p) Finset.univ ≤ J (mix D q) Finset.univ
  rw [hc',hv]
  exact hmin.2 (hu p hp)

#print axioms theorem1

end
end MAIS.O2.Sparse
