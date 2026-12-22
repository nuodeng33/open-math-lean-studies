module

public import StructureCompetition.MatrixPolynomial.SharpRanges

/-!
# Geometry of descending ranges

Every descending closed range is exactly the intersection of its
two increasing neighbors at the sharp degree bound. Distinct descending
ranges are strictly ordered and separated by private points.
-/

@[expose] public section

namespace StructureCompetition.MatrixPolynomial

open Set

variable {P : OddPosLeadPoly} {i j : ℕ} {x y z : ℝ}

lemma descent_mem_iff (P : OddPosLeadPoly) (hi : 2*i+1 < P.numExtr) :
    z ∈ (P.closedRange ⟨2*i+1,by omega⟩).toSet ↔
      criticalValues P ⟨2*i+1,hi⟩ ≤ z ∧ z ≤ criticalValues P ⟨2*i,by omega⟩ := by
  have hd : criticalValues P ⟨2*i+1,hi⟩ < criticalValues P ⟨2*i,by omega⟩ :=
    P.eval_extr_decreasing hi
  rw [← branchBand_zero,branchBand]
  dsimp only
  rw [dite_eq_right (by omega : 2*i+1 ≠ 0),dite_eq_left hi,add_zero,sub_zero]
  constructor
  · rintro ⟨h,k⟩
    exact ⟨h.elim (fun ha => hd.le.trans ha) id, k.elim id (fun hb => hb.trans hd.le)⟩
  exact fun h => ⟨.inr h.1,.inl h.2⟩

lemma sharp_rise_gap (h : P.tau = (P.p.natDegree+1)/2)
    (hl : 0 < 2*i) (hr : 2*i < P.numExtr) :
    criticalValues P ⟨2*i-1,by omega⟩ < criticalValues P ⟨2*i,hr⟩ := by
  have hn := numExtr_of_sharp h
  obtain ⟨z,hz⟩ := rise_private_exists h ⟨i,by omega⟩
  have h₁ : 2*(i-1)+1 < P.numExtr := by omega
  have h₂ : 2*i+1 < P.numExtr := by omega
  rw [show (⟨2*i-1,by omega⟩ : Fin P.numExtr) = ⟨2*(i-1)+1,h₁⟩ from Fin.ext (by simp;omega)]
  exact (P.eval_extr_decreasing h₁).trans ((hz.after_max (by simp;omega) h₁).trans
    ((hz.before_min le_rfl h₂).trans (P.eval_extr_decreasing h₂)))

lemma sharp_rise_mem_iff (h : P.tau = (P.p.natDegree+1)/2) (hi : 2*i ≤ P.numExtr) :
    z ∈ (P.closedRange ⟨2*i,by omega⟩).toSet ↔
      (∀ h : 0 < 2*i, criticalValues P ⟨2*i-1,by omega⟩ ≤ z) ∧
      (∀ h : 2*i < P.numExtr, z ≤ criticalValues P ⟨2*i,h⟩) := by
  refine ⟨?_,fun hz => rise_mem P hi hz.1 hz.2⟩
  rw [← branchBand_zero, branchBand]
  dsimp only
  split
  next he =>
    intro hz
    refine ⟨fun _ => by omega,fun hr => ?_⟩
    rw [dite_eq_left (by omega : 0 < P.numExtr), sub_zero] at hz
    simpa only [he] using hz
  next he =>
    split
    next hr =>
      have hg := sharp_rise_gap h (by omega) hr
      rw [add_zero,sub_zero]
      rintro ⟨ha|ha,hb|hb⟩ <;> constructor <;> intro _ <;> linarith
    next hr =>
      intro hz
      rw [add_zero] at hz
      refine ⟨fun _ => ?_,fun h' => (hr h').elim⟩
      simpa only [show 2*i = P.numExtr by omega] using hz

/-- The manuscript's two inclusions, strengthened to exact intersection. -/
theorem sharp_descent_eq (h : P.tau = (P.p.natDegree+1)/2) (hi : 2*i+1 < P.numExtr) :
    (P.closedRange ⟨2*i+1,by omega⟩).toSet =
      (P.closedRange ⟨2*i,by omega⟩).toSet ∩ (P.closedRange ⟨2*(i+1),by omega⟩).toSet := by
  have hn := numExtr_of_sharp h
  obtain ⟨a,ha⟩ := rise_private_exists h ⟨i,by omega⟩
  obtain ⟨b,hb⟩ := rise_private_exists h ⟨i+1,by omega⟩
  ext z
  rw [descent_mem_iff P hi,Set.mem_inter_iff,sharp_rise_mem_iff h (by omega : 2*i ≤ P.numExtr),
    sharp_rise_mem_iff h (by omega : 2*(i+1) ≤ P.numExtr)]
  have he : (⟨2*(i+1)-1,by omega⟩ : Fin P.numExtr) = ⟨2*i+1,hi⟩ := Fin.ext (by simp;omega)
  constructor
  · rintro ⟨hl,hr⟩
    refine ⟨⟨?_,fun _ => hr⟩,⟨fun _ => by rw [he]; exact hl,?_⟩⟩
    · intro hi'
      have hk : 2*(i-1)+1 < P.numExtr := by omega
      rw [show (⟨2*i-1,by omega⟩ : Fin P.numExtr) = ⟨2*(i-1)+1,hk⟩ from Fin.ext (by simp;omega)]
      exact ((P.eval_extr_decreasing hk).trans (ha.after_max (by simp;omega) hk)).le.trans
        ((ha.before_min le_rfl hi).le.trans hl)
    · intro hj
      have hk : 2*(i+1)+1 < P.numExtr := by omega
      exact hr.trans ((hb.after_max (by simp) hi).le.trans
        ((hb.before_min le_rfl hk).trans (P.eval_extr_decreasing hk)).le)
  · rintro ⟨⟨_,hr⟩,hl,_⟩
    have hl' := hl (by omega)
    rw [he] at hl'
    exact ⟨hl',hr (by omega)⟩

theorem sharp_descents_ordered (h : P.tau = (P.p.natDegree+1)/2)
    (hij : i < j) (hj : 2*j+1 < P.numExtr)
    (hx : x ∈ (P.closedRange ⟨2*i+1,by omega⟩).toSet)
    (hy : y ∈ (P.closedRange ⟨2*j+1,by omega⟩).toSet) : x < y := by
  have hn := numExtr_of_sharp h
  have hi : 2*i+1 < P.numExtr := by omega
  obtain ⟨z,hz⟩ := rise_private_exists h ⟨j,by omega⟩
  exact ((descent_mem_iff P hi).mp hx).2.trans_lt
    ((hz.after_max hij hi).trans ((hz.before_min le_rfl hj).trans_le ((descent_mem_iff P hj).mp hy).1))

end StructureCompetition.MatrixPolynomial
