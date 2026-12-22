module

public import StructureCompetition.MomentComparison.Induced

/-! Conic reduction with labels retained, including the dimension-zero case. -/
@[expose] public section
namespace StructureCompetition.MomentComparison
open Filter Topology Metric Module
open scoped RealInnerProductSpace
noncomputable section

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable {ι : Type*} {n : ℕ}

def Conic (f : ι → V) : Set V :=
  {z | ∃ (n : ℕ) (a : Fin n → ι) (w : Fin n → ℝ),
    (∀ i, 0 ≤ w i) ∧ ∑ i, w i • f (a i) = z}

namespace Conic

variable {f : ι → V} {z y : V}

lemma zero (f : ι → V) : 0 ∈ Conic f :=
  ⟨0,Fin.elim0,Fin.elim0,by simp,by simp⟩

lemma generator (f : ι → V) (i : ι) : f i ∈ Conic f :=
  ⟨1,fun _ => i,fun _ => 1,by simp,by simp⟩

lemma add (hz : z ∈ Conic f) (hy : y ∈ Conic f) : z+y ∈ Conic f := by
  obtain ⟨m,a,w,h,rfl⟩ := hz
  obtain ⟨k,b,v,g,rfl⟩ := hy
  refine ⟨m+k,Fin.append a b,Fin.append w v,?_,?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_)
    · rw [Fin.append_left]; apply h
    · rw [Fin.append_right]; apply g
  · rw [Fin.sum_univ_add]
    simp only [Fin.append_left,Fin.append_right]

lemma scale (hz : z ∈ Conic f) {c : ℝ} (hc : 0 ≤ c) : c • z ∈ Conic f := by
  obtain ⟨m,a,w,h,rfl⟩ := hz
  exact ⟨m,a,fun i => c*w i,fun i => mul_nonneg hc (h i),by simp [Finset.smul_sum,mul_smul]⟩

lemma convex (f : ι → V) : Convex ℝ (Conic f) :=
  fun _ hz _ hy _ _ ha hb _ => add (scale hz ha) (scale hy hb)

lemma relation {x : Fin n → V} (h : ¬LinearIndependent ℝ x) :
    ∃ g : Fin n → ℝ, ∑ i, g i • x i = 0 ∧ ∃ i, 0 < g i := by
  obtain ⟨g,hg,i,hi⟩ := Fintype.not_linearIndependent_iff.mp h
  rcases hi.lt_or_gt with e|e
  · exact ⟨fun j => -g j,by simp [neg_smul,Finset.sum_neg_distrib,hg],i,neg_pos.mpr e⟩
  exact ⟨g,hg,i,e⟩

lemma reduce {x : Fin n → V} {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i)
    (h : ¬LinearIndependent ℝ x) :
    ∃ (v : Fin n → ℝ) (j : Fin n), (∀ i, 0 ≤ v i) ∧ v j = 0 ∧
      ∑ i, v i • x i = ∑ i, w i • x i := by
  obtain ⟨g,hg,k,hk⟩ := relation h
  let s := Finset.univ.filter (fun i => 0 < g i)
  obtain ⟨j,hj,hm⟩ := s.exists_min_image (fun i => w i/g i) ⟨k,Finset.mem_filter.mpr ⟨by simp,hk⟩⟩
  have hp := (Finset.mem_filter.mp hj).2
  let c := w j/g j
  have hc : 0 ≤ c := div_nonneg (hw j) hp.le
  refine ⟨fun i => w i - c*g i, j, ?_, sub_eq_zero.mpr (div_mul_cancel₀ _ hp.ne').symm, ?_⟩
  · intro i
    apply sub_nonneg.mpr
    by_cases hi : 0 < g i
    · exact (le_div_iff₀ hi).mp (hm i (Finset.mem_filter.mpr ⟨by simp,hi⟩))
    exact (mul_nonpos_of_nonneg_of_nonpos hc (not_lt.mp hi)).trans (hw i)
  simp only [sub_smul,mul_smul,Finset.sum_sub_distrib,← Finset.smul_sum,hg,smul_zero,sub_zero]

theorem thin (a : Fin n → ι) (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ (m : ℕ) (b : Fin m → ι) (v : Fin m → ℝ), (∀ i, 0 ≤ v i) ∧
      LinearIndependent ℝ (fun i => f (b i)) ∧ ∑ i, v i • f (b i) = ∑ i, w i • f (a i) := by
  induction n with
  | zero => exact ⟨0,a,w,hw,linearIndependent_empty_type,rfl⟩
  | succ n ih =>
    by_cases h : LinearIndependent ℝ (fun i => f (a i))
    · exact ⟨_,a,w,hw,h,rfl⟩
    obtain ⟨v,j,hv,hz,he⟩ := reduce hw h
    rw [Fin.sum_univ_succAbove _ j,hz,zero_smul,zero_add] at he
    rw [← he]
    exact ih (fun i => a (j.succAbove i)) (fun i => v (j.succAbove i)) (fun i => hv _)

theorem bounded [FiniteDimensional ℝ V] (hz : z ∈ Conic f) :
    ∃ (m : ℕ) (b : Fin m → ι) (v : Fin m → ℝ), m ≤ finrank ℝ V ∧
      (∀ i, 0 ≤ v i) ∧ ∑ i, v i • f (b i) = z := by
  obtain ⟨n,a,w,hw,rfl⟩ := hz
  obtain ⟨m,b,v,hv,h,he⟩ := thin (f := f) a w hw
  exact ⟨m,b,v,by simpa using h.fintype_card_le_finrank,hv,he⟩

lemma sum {κ : Type*} (s : Finset κ) {v : κ → V} (h : ∀ i ∈ s, v i ∈ Conic f) :
    ∑ i ∈ s, v i ∈ Conic f := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.sum_empty]; exact zero _
  | @insert b s hb ih =>
    rw [Finset.sum_insert hb]
    exact add (h b (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma of_generators {U : Type*} [AddCommGroup U] [Module ℝ U] {κ : Type*} {g : κ → U}
    (φ : V →ₗ[ℝ] U) (h : ∀ i, φ (f i) ∈ Conic g) (hz : z ∈ Conic f) : φ z ∈ Conic g := by
  obtain ⟨n,a,w,hw,rfl⟩ := hz
  rw [map_sum]
  refine sum _ fun i _ => ?_
  rw [map_smul]
  exact scale (h _) (hw i)

end Conic

end

end StructureCompetition.MomentComparison
