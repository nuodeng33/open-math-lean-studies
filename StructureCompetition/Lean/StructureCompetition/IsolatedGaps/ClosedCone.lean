module

public import StructureCompetition.IsolatedGaps.Hyperplane

/-! The closure of the actual union is a closed cone and contains the whole leading hyperplane. -/
@[expose] public section
namespace StructureCompetition.IsolatedGaps
open PencilSelection Polynomial Submodule Module Set Topology Filter
open scoped Polynomial
noncomputable section

variable {d : ℕ} {P : ℝ[X] → Prop} {a : ℝ} {l : Level} {c : ℝ}

lemma saturated_scale (hs : ∀ p, P p → P (C a*p)) (ha : a ≠ 0) {x : VectorAt d}
    (hx : x ∈ saturate d P) : a • x ∈ saturate d P := by
  obtain ⟨p,hp,hd,ht,b,r,hb,rfl⟩ := hx
  refine ⟨C a*p,hs p hp,(natDegree_C_mul ha).trans hd,
    by rw [coeff_C_mul];exact mul_ne_zero ha ht,b,r,hb,?_⟩
  rw [C_mul_comp]
  funext i
  rw [Pi.smul_apply,coordinates,coordinates,coeff_C_mul,smul_eq_mul]

lemma after_scale {n : ℕ} {p : ℝ[X]} (h : After l n p) (a : ℝ) : After l n (C a*p) := by
  obtain ⟨V,hv,U,hu,hp⟩ := h
  exact ⟨V,hv,U,hu,mul_C_mem _ hp⟩

lemma added_scale {x : VectorAt l.degree} (hx : x ∈ added l) (ha : a ≠ 0) :
    a • x ∈ added l := by
  cases l
  · exact (Set.notMem_empty _ hx).elim
  · exact (Set.notMem_empty _ hx).elim
  exact saturated_scale (P := After .six 2) (fun _ h => after_scale h a) ha hx

lemma total_scale {x : VectorAt l.degree} (hx : x ∈ total l c) (ha : a ≠ 0) :
    a • x ∈ total l c := by
  rcases hx with h|h
  · exact Or.inl (saturated_scale (P := InImage l c) (fun _ h => h.scale a) ha h)
  exact Or.inr (added_scale h ha)

lemma lower_zero (l : Level) (c : ℝ) : 0 ∈ closure (total l c) := by
  refine closure_mono subset_union_left (drop_closure ?_ c)
  exact make_get (0 : VectorAt l.degree) ⟨l.degree,by omega⟩

theorem closure_scale {x : VectorAt l.degree} (hx : x ∈ closure (total l c)) (a : ℝ) :
    a • x ∈ closure (total l c) := by
  by_cases h : a = 0
  · rw [h,zero_smul]
    exact lower_zero l c
  exact map_mem_closure (show Continuous (fun y : VectorAt l.degree => a • y) by fun_prop) hx (fun _ he => total_scale he h)

theorem closure_interior (l : Level) (c : ℝ) :
    (interior (closure (total l c))).Nonempty :=
  (region_nonempty l).mono (interior_maximal
    ((region_closure l c).trans (closure_mono subset_union_left)) (negative_open l))

end

end StructureCompetition.IsolatedGaps
