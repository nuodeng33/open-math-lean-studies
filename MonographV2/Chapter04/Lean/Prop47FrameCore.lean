module
public import DropUnion.FramePublicAPI
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
@[expose] public section
namespace MultiplicationBudget.DropUnion
namespace Prop47FrameCore
open Filter Topology Set Metric
noncomputable section

/-- Linear map on `E32` defined by `matVec33 P`. -/
def matVec33Lin (P : Mat33) : E32 →ₗ[ℝ] E32 where
  toFun := matVec33 P
  map_add' x y := by
    ext r
    simp only [Pi.add_apply, matVec33]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => by ring
  map_smul' a x := by
    ext r
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, matVec33, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => by ring

@[simp] lemma matVec33Lin_apply (P : Mat33) (x : E32) :
    matVec33Lin P x = matVec33 P x := rfl

/-- Fixed-point subspace `{x : E32 | matVec33 P x = x}` (equal to `range P` when `P² = P`). -/
def subspaceOfProj (P : Mat33) : Submodule ℝ E32 :=
  LinearMap.ker (matVec33Lin P - LinearMap.id)

lemma mem_subspaceOfProj_iff (P : Mat33) (x : E32) :
    x ∈ subspaceOfProj P ↔ matVec33 P x = x := by
  simp [subspaceOfProj, LinearMap.mem_ker, sub_eq_zero]

lemma matVec33_projOfFrame (F : Fin 8 → E32) (x : E32) :
    matVec33 (projOfFrame F) x = ∑ i : Fin 8, dot33 (F i) x • F i := by
  ext r
  unfold matVec33 projOfFrame dot33
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  trans ∑ c : Fin 33, ∑ i : Fin 8, (F i c * x c) * F i r
  · refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => by ring
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_mul]

lemma projOfFrame_symm (F : Fin 8 → E32) :
    matTr33 (projOfFrame F) = projOfFrame F := by
  ext r c
  unfold matTr33 projOfFrame
  refine Finset.sum_congr rfl fun i _ => mul_comm _ _

lemma matVec33_matMul33 (A B : Mat33) (x : E32) :
    matVec33 (matMul33 A B) x = matVec33 A (matVec33 B x) := by
  ext r
  unfold matVec33 matMul33
  trans ∑ c : Fin 33, ∑ k : Fin 33, A r k * (B k c * x c)
  · refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => by ring
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => by rw [← Finset.mul_sum]

lemma projOfFrame_idem {F : Fin 8 → E32} (hF : IsFrame8 F) :
    matMul33 (projOfFrame F) (projOfFrame F) = projOfFrame F := by
  ext r c
  have hv := congrFun (matVec33_matMul33 (projOfFrame F) (projOfFrame F) (ebasis c)) r
  have he : ∀ A : Mat33, A r c = matVec33 A (ebasis c) r := by
    intro A; unfold matVec33 ebasis; simp
  rw [he (matMul33 (projOfFrame F) (projOfFrame F)), hv]
  have h1 : matVec33 (projOfFrame F) (ebasis c) = ∑ j : Fin 8, F j c • F j := by
    rw [matVec33_projOfFrame]
    refine Finset.sum_congr rfl fun j _ => by rw [dot33_ebasis_right]
  rw [h1, matVec33_projOfFrame]
  have hdot : ∀ i : Fin 8, dot33 (F i) (∑ j : Fin 8, F j c • F j) = F i c := by
    intro i
    trans ∑ j : Fin 8, F j c * dot33 (F i) (F j)
    · unfold dot33
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      trans ∑ k : Fin 33, ∑ j : Fin 8, F j c * (F i k * F j k)
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => by rw [← Finset.mul_sum]
    · rw [Finset.sum_eq_single i]
      · simp [hF i i]
      · intro j _ hji; simp [hF i j, Ne.symm hji]
      · intro hnot; exact (hnot (Finset.mem_univ i)).elim
  simp only [hdot, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  unfold projOfFrame
  refine Finset.sum_congr rfl fun i _ => mul_comm _ _

lemma isFrame8_linearIndependent {F : Fin 8 → E32} (hF : IsFrame8 F) :
    LinearIndependent ℝ F := by
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  have hd : dot33 (∑ j : Fin 8, a j • F j) (F i) = 0 := by rw [ha]; simp [dot33]
  have hcalc : dot33 (∑ j : Fin 8, a j • F j) (F i) = a i := by
    trans ∑ j : Fin 8, a j * dot33 (F j) (F i)
    · unfold dot33
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      trans ∑ k : Fin 33, ∑ j : Fin 8, a j * (F j k * F i k)
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => by ring
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => by rw [← Finset.mul_sum]
    · rw [Finset.sum_eq_single i]
      · simp [hF i i]
      · intro j _ hji; simp [hF j i, hji]
      · intro hnot; exact (hnot (Finset.mem_univ i)).elim
  linarith only [hd, hcalc]

lemma subspaceOfProj_projOfFrame {F : Fin 8 → E32} (hF : IsFrame8 F) :
    subspaceOfProj (projOfFrame F) = Submodule.span ℝ (Set.range F) := by
  apply le_antisymm
  · intro x hx
    rw [mem_subspaceOfProj_iff] at hx
    rw [← hx, matVec33_projOfFrame]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    change F i ∈ subspaceOfProj (projOfFrame F)
    rw [mem_subspaceOfProj_iff, matVec33_projOfFrame, Finset.sum_eq_single i]
    · have h1 : dot33 (F i) (F i) = 1 := by simpa using hF i i
      rw [h1, one_smul]
    · intro j _ hji
      have h0 : dot33 (F j) (F i) = 0 := by simpa [hji] using hF j i
      rw [h0, zero_smul]
    · intro hnot; exact (hnot (Finset.mem_univ i)).elim

lemma dot33_matVec33_symm {P : Mat33} (hsym : matTr33 P = P) (x y : E32) :
    dot33 (matVec33 P x) y = dot33 x (matVec33 P y) := by
  unfold dot33 matVec33
  trans ∑ r : Fin 33, ∑ c : Fin 33, P r c * x c * y r
  · refine Finset.sum_congr rfl fun r _ => by rw [Finset.sum_mul]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hrc : P r c = P c r := congrFun (congrFun hsym c) r
    rw [hrc]
    ring

/-- Canonical uniqueness of Grassmannian projectors: any two orthonormal 8-frames spanning the
same 8-dimensional subspace determine the exact same projector `Mat33`. -/
theorem projOfFrame_eq_of_span_eq {F₁ F₂ : Fin 8 → E32}
    (h₁ : IsFrame8 F₁) (h₂ : IsFrame8 F₂)
    (hspan : Submodule.span ℝ (Set.range F₁) = Submodule.span ℝ (Set.range F₂)) :
    projOfFrame F₁ = projOfFrame F₂ := by
  ext r c
  have he : ∀ A : Mat33, A r c = matVec33 A (ebasis c) r := by
    intro A; unfold matVec33 ebasis; simp
  rw [he (projOfFrame F₁), he (projOfFrame F₂)]
  suffices hv : ∀ x : E32, matVec33 (projOfFrame F₁) x = matVec33 (projOfFrame F₂) x by
    rw [hv]
  intro x
  let d := matVec33 (projOfFrame F₁) x - matVec33 (projOfFrame F₂) x
  have hd_mem : d ∈ Submodule.span ℝ (Set.range F₁) := by
    have h1 : matVec33 (projOfFrame F₁) x ∈ subspaceOfProj (projOfFrame F₁) := by
      rw [mem_subspaceOfProj_iff, ← matVec33_matMul33, projOfFrame_idem h₁]
    have h2 : matVec33 (projOfFrame F₂) x ∈ subspaceOfProj (projOfFrame F₂) := by
      rw [mem_subspaceOfProj_iff, ← matVec33_matMul33, projOfFrame_idem h₂]
    rw [subspaceOfProj_projOfFrame h₁] at h1
    rw [subspaceOfProj_projOfFrame h₂, ← hspan] at h2
    exact Submodule.sub_mem _ h1 h2
  have hd_perp : ∀ y ∈ Submodule.span ℝ (Set.range F₁), dot33 d y = 0 := by
    intro y hy
    have hy1 : matVec33 (projOfFrame F₁) y = y := by
      rwa [← subspaceOfProj_projOfFrame h₁, mem_subspaceOfProj_iff] at hy
    have hy2 : matVec33 (projOfFrame F₂) y = y := by
      rw [hspan, ← subspaceOfProj_projOfFrame h₂, mem_subspaceOfProj_iff] at hy
      exact hy
    dsimp [d]
    rw [dot33_sub_left, dot33_matVec33_symm (projOfFrame_symm F₁),
      dot33_matVec33_symm (projOfFrame_symm F₂), hy1, hy2, sub_self]
  have hnorm0 : normSq33 d = 0 := hd_perp d hd_mem
  exact sub_eq_zero.mp ((normSq33_eq_zero_iff d).mp hnorm0)

theorem finrank_subspaceOfProj_eq_8 {P : Mat33} (hP : P ∈ Gr8) :
    Module.finrank ℝ (subspaceOfProj P) = 8 := by
  rcases hP with ⟨F, hF, rfl⟩
  rw [subspaceOfProj_projOfFrame hF, finrank_span_eq_card (isFrame8_linearIndependent hF),
    Fintype.card_fin]

theorem mem_Gr8_symm_idem {P : Mat33} (hP : P ∈ Gr8) :
    matTr33 P = P ∧ matMul33 P P = P := by
  rcases hP with ⟨F, hF, rfl⟩
  exact ⟨projOfFrame_symm F, projOfFrame_idem hF⟩

theorem span_gramSchmidt8 {G : Fin 8 → E32} (hli : LinearIndependent ℝ G) :
    IsFrame8 (gramSchmidt8 G) ∧
      Submodule.span ℝ (Set.range (gramSchmidt8 G)) = Submodule.span ℝ (Set.range G) := by
  have hfr : IsFrame8 (gramSchmidt8 G) := gsStep_orthonormal hli
  have hsub : Submodule.span ℝ (Set.range (gramSchmidt8 G)) ≤ Submodule.span ℝ (Set.range G) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    obtain ⟨c, _, hceq⟩ := gsStep_low_comb G i.val i.isLt
    change gsStep i.val G ∈ Submodule.span ℝ (Set.range G)
    rw [hceq]
    exact Submodule.sum_mem _ fun idx _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨idx, rfl⟩)
  have hrank1 : Module.finrank ℝ (Submodule.span ℝ (Set.range (gramSchmidt8 G))) = 8 := by
    rw [finrank_span_eq_card (isFrame8_linearIndependent hfr), Fintype.card_fin]
  have hrank2 : Module.finrank ℝ (Submodule.span ℝ (Set.range G)) = 8 := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  exact ⟨hfr, Submodule.eq_of_le_of_finrank_eq hsub (hrank1.trans hrank2.symm)⟩

/-- Any `P ∈ Gr8` fixing 8 linearly independent vectors `G : Fin 8 → E32` has range `span G`
and equals `projOfFrame (gramSchmidt8 G)`. -/
theorem eq_projOfFrame_gramSchmidt8_of_fixes {P : Mat33} (hP : P ∈ Gr8)
    {G : Fin 8 → E32} (hli : LinearIndependent ℝ G)
    (hfix : ∀ i : Fin 8, matVec33 P (G i) = G i) :
    subspaceOfProj P = Submodule.span ℝ (Set.range G) ∧
      P = projOfFrame (gramSchmidt8 G) := by
  rcases hP with ⟨F, hF, rfl⟩
  have hle : Submodule.span ℝ (Set.range G) ≤ subspaceOfProj (projOfFrame F) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    change G i ∈ subspaceOfProj (projOfFrame F)
    rw [mem_subspaceOfProj_iff]
    exact hfix i
  have hrG : Module.finrank ℝ (Submodule.span ℝ (Set.range G)) = 8 := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hrF : Module.finrank ℝ (subspaceOfProj (projOfFrame F)) = 8 :=
    finrank_subspaceOfProj_eq_8 ⟨F, hF, rfl⟩
  have heq_sub : Submodule.span ℝ (Set.range G) = subspaceOfProj (projOfFrame F) :=
    Submodule.eq_of_le_of_finrank_eq hle (hrG.trans hrF.symm)
  obtain ⟨hgs_fr, hgs_span⟩ := span_gramSchmidt8 hli
  have hspan_F_gs : Submodule.span ℝ (Set.range F) =
      Submodule.span ℝ (Set.range (gramSchmidt8 G)) := by
    rw [← subspaceOfProj_projOfFrame hF, ← heq_sub, hgs_span]
  exact ⟨heq_sub.symm, projOfFrame_eq_of_span_eq hF hgs_fr hspan_F_gs⟩

#print axioms eq_projOfFrame_gramSchmidt8_of_fixes
#print axioms subspaceOfProj_projOfFrame
end
end Prop47FrameCore
end MultiplicationBudget.DropUnion
