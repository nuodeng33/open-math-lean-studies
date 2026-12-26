module

public import DropUnion.PolyRowsCore
public import BCWire.Images
public import DropUnion.PrefixAndExclusion
public import DropUnion.FramePublicAPI
public import StructureCompetition.SemiGeometry

/-! DROP-FLAG intro & §§1–2; DROP-B intro & §1; DROP-UNION intro & §1:
1. Canonical correspondence between rank-8 orthogonal projectors `P ∈ Gr8 ⊆ Mat33` and
   8-dimensional subspaces `W = subspaceOfProj P ⊆ E32` (`Π₃₂ ≅ ℝ³³`), together with
   `Gr8Pi31 = {P ∈ Gr8 | P 32 32 = 0} = {P ∈ Gr8 | matVec33 P e32 = 0}`.
2. Compactness (`IsCompact`), closedness (`IsClosed`), and semialgebraicity (`Semi`) of
   `Gr8` and `Gr8Pi31`.
3. Concrete actual final 8-space families `ActualSpacesA`, `ActualSpacesB`, `ActualSpacesC ⊆ Gr8`
   defined directly from `AScalar.Wiring.head.rows`, `BCWire.B.Wire.head.rows`, and
   `BCWire.C.Wire.head.rows`, proved equal both to the unrestricted wire families, the
   `Rank32.wire` 8-generator spans (`wirePolyBasis35` / `wireBasis8`), and the abstract
   6-product stage history spaces.
4. Concrete Grassmannian closures `OmegaA`, `OmegaB`, `OmegaC`, `OmegaUnion = OmegaA ∪ OmegaB ∪ OmegaC`,
   degree-drop loci `DropLocusA`, `DropLocusB`, `DropLocusC`, `DropLocusUnion`, and framed Stiefel
   bundles `OmegaHatA`, `OmegaHatB`, `OmegaHatC`, `OmegaHatUnion`, with proofs of `⊆ Gr8`,
   `IsCompact`, `IsClosed`, and `Semi`. -/
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Filter Topology Set Metric Polynomial
open StructureCompetition.RealProjection StructureCompetition.SemiGeometry
noncomputable section

/-! ### Part I: Polynomial Map (`PMap`) Helpers on Finite Pi Types & Truncated Polynomials -/

lemma isPoly_mat_entry (r c : Fin 33) :
    IsPoly (fun P : Mat33 => P r c) :=
  ((PMap.proj c).comp (PMap.proj r)).scalar

lemma pmap_polyToE32_of_isPolyRows {E : Type*} [AddCommGroup E] [Module ℝ E]
    {P : E → ℝ[X]} (hP : IsPolyRows P) :
    PMap (fun x => polyToE32 (P x)) :=
  pmap_real_pi fun k => hP k.val

/-! ### Part II: Canonical Subspace–Projector Theory on `Gr8` and `Gr8Pi31` -/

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

/-- Kernel / orthogonal-complement subspace `{x : E32 | matVec33 P x = 0}`. -/
def perpOfProj (P : Mat33) : Submodule ℝ E32 :=
  LinearMap.ker (matVec33Lin P)

lemma mem_perpOfProj_iff (P : Mat33) (x : E32) :
    x ∈ perpOfProj P ↔ matVec33 P x = 0 :=
  Iff.rfl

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

lemma matVec33_projOfFrame_eq_zero_iff {F : Fin 8 → E32} (hF : IsFrame8 F) (x : E32) :
    matVec33 (projOfFrame F) x = 0 ↔
      ∀ y ∈ Submodule.span ℝ (Set.range F), dot33 x y = 0 := by
  constructor
  · intro hx y hy
    rw [← subspaceOfProj_projOfFrame hF, mem_subspaceOfProj_iff] at hy
    rw [← hy, ← dot33_matVec33_symm (projOfFrame_symm F), hx]
    simp [dot33]
  · intro hperp
    rw [matVec33_projOfFrame]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h0 : dot33 (F i) x = 0 := by
      rw [dot33_comm]
      exact hperp (F i) (Submodule.subset_span ⟨i, rfl⟩)
    rw [h0, zero_smul]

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

theorem matVec33_sub_self_perp {P : Mat33} (hP : P ∈ Gr8) (x : E32) :
    matVec33 P (x - matVec33 P x) = 0 := by
  change matVec33Lin P (x - matVec33 P x) = 0
  rw [map_sub]
  change matVec33 P x - matVec33 P (matVec33 P x) = 0
  rw [← matVec33_matMul33, (mem_Gr8_symm_idem hP).2, sub_self]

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

/-- Canonical orthogonal projector of any 8-dimensional subspace `U ⊆ E32`. -/
def projOfSubspace8 (U : Submodule ℝ E32) : Mat33 :=
  if h : Module.finrank ℝ U = 8 then
    let B := (Module.finBasis ℝ U).reindex (finCongr h)
    projOfFrame (gramSchmidt8 (fun i : Fin 8 => (B i : E32)))
  else 0

theorem projOfSubspace8_spec {U : Submodule ℝ E32} (hU : Module.finrank ℝ U = 8) :
    projOfSubspace8 U ∈ Gr8 ∧ subspaceOfProj (projOfSubspace8 U) = U := by
  unfold projOfSubspace8
  simp only [hU, ↓reduceDIte]
  let B := (Module.finBasis ℝ U).reindex (finCongr hU)
  let G : Fin 8 → E32 := fun i => (B i : E32)
  have hli : LinearIndependent ℝ G :=
    B.linearIndependent.map' U.subtype U.ker_subtype
  have hspanG : Submodule.span ℝ (Set.range G) = U := by
    have h1 := congrArg (Submodule.map U.subtype) B.span_eq
    rw [Submodule.map_span, Submodule.map_subtype_top, ← Set.range_comp] at h1
    exact h1
  obtain ⟨hfr, hgs_span⟩ := span_gramSchmidt8 hli
  exact ⟨⟨gramSchmidt8 G, hfr, rfl⟩,
    (subspaceOfProj_projOfFrame hfr).trans (hgs_span.trans hspanG)⟩

theorem projOfSubspace8_eq_of_basis {U : Submodule ℝ E32} {G : Fin 8 → E32}
    (hli : LinearIndependent ℝ G) (hspan : Submodule.span ℝ (Set.range G) = U) :
    projOfSubspace8 U = projOfFrame (gramSchmidt8 G) := by
  have hU : Module.finrank ℝ U = 8 := by
    rw [← hspan, finrank_span_eq_card hli, Fintype.card_fin]
  obtain ⟨hP, hsub⟩ := projOfSubspace8_spec hU
  have hfix : ∀ i : Fin 8, matVec33 (projOfSubspace8 U) (G i) = G i := by
    intro i
    rw [← mem_subspaceOfProj_iff, hsub, ← hspan]
    exact Submodule.subset_span ⟨i, rfl⟩
  exact (eq_projOfFrame_gramSchmidt8_of_fixes hP hli hfix).2

theorem Gr8Pi31_subset_Gr8 : Gr8Pi31 ⊆ Gr8 := by
  rintro _ ⟨F, ⟨hF, _⟩, rfl⟩
  exact ⟨F, hF, rfl⟩

/-- Algebraic characterization of `Gr8Pi31`: `P ∈ Gr8Pi31 ↔ P ∈ Gr8 ∧ P 32 32 = 0`
(equivalently `matVec33 P e32 = 0`). -/
theorem mem_Gr8Pi31_iff (P : Mat33) :
    P ∈ Gr8Pi31 ↔ P ∈ Gr8 ∧ P (Fin.last 32) (Fin.last 32) = 0 := by
  constructor
  · rintro ⟨F, ⟨hF, hpi⟩, rfl⟩
    refine ⟨⟨F, hF, rfl⟩, ?_⟩
    unfold projOfFrame
    refine Finset.sum_eq_zero fun i _ => ?_
    have h0 : F i (Fin.last 32) = 0 := hpi i
    rw [h0, zero_mul]
  · rintro ⟨⟨F, hF, rfl⟩, h0⟩
    refine ⟨F, ⟨hF, fun i => ?_⟩, rfl⟩
    unfold projOfFrame at h0
    have hall := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => mul_self_nonneg (F j (Fin.last 32)))).mp h0
    exact mul_self_eq_zero.mp (hall i (Finset.mem_univ i))

theorem mem_Gr8Pi31_iff_matVec33_e32 (P : Mat33) :
    P ∈ Gr8Pi31 ↔ P ∈ Gr8 ∧ matVec33 P e32 = 0 := by
  rw [mem_Gr8Pi31_iff]
  constructor
  · rintro ⟨hP, h32⟩
    refine ⟨hP, ?_⟩
    rcases hP with ⟨F, hF, rfl⟩
    have hpi : ∀ i : Fin 8, F i (Fin.last 32) = 0 := by
      unfold projOfFrame at h32
      intro i
      have hall := (Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ => mul_self_nonneg (F j (Fin.last 32)))).mp h32
      exact mul_self_eq_zero.mp (hall i (Finset.mem_univ i))
    rw [matVec33_projOfFrame]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [dot33_e32_right, hpi i, zero_smul]
  · rintro ⟨hP, he⟩
    refine ⟨hP, ?_⟩
    have hlast := congrFun he (Fin.last 32)
    unfold matVec33 e32 ebasis at hlast
    simpa using hlast

/-! ### Part III: Compactness & Semialgebraicity (`Semi`) of `Gr8` and `Gr8Pi31` -/

theorem isCompact_stiefel8 : IsCompact {F : Fin 8 → E32 | IsFrame8 F} := by
  have hclosed : IsClosed {F : Fin 8 → E32 | IsFrame8 F} := by
    have heq : {F : Fin 8 → E32 | IsFrame8 F} =
        ⋂ i : Fin 8, ⋂ j : Fin 8,
          {F : Fin 8 → E32 | dot33 (F i) (F j) = if i = j then 1 else 0} := by
      ext F; simp [IsFrame8]
    rw [heq]
    refine isClosed_iInter fun i => isClosed_iInter fun j => ?_
    exact isClosed_eq (cont_dot33 (continuous_apply i) (continuous_apply j)) continuous_const
  have hbox : IsCompact (Icc (-1 : Fin 8 → E32) 1) := isCompact_Icc
  refine hbox.of_isClosed_subset hclosed ?_
  intro F hF
  have hbound : ∀ i : Fin 8, ∀ k : Fin 33, -1 ≤ F i k ∧ F i k ≤ 1 := by
    intro i k
    have h1 : ∑ j : Fin 33, F i j * F i j = 1 := by simpa [IsFrame8, dot33] using hF i i
    have hle : F i k * F i k ≤ ∑ j : Fin 33, F i j * F i j :=
      Finset.single_le_sum (fun j _ => mul_self_nonneg (F i j)) (Finset.mem_univ k)
    have hsq : F i k * F i k ≤ 1 := hle.trans_eq h1
    constructor <;> nlinarith [sq_nonneg (F i k + 1), sq_nonneg (F i k - 1)]
  exact ⟨fun i k => (hbound i k).1, fun i k => (hbound i k).2⟩

theorem isCompact_Gr8 : IsCompact Gr8 :=
  isCompact_stiefel8.image cont_projOfFrame

theorem isClosed_Gr8 : IsClosed Gr8 :=
  isCompact_Gr8.isClosed

theorem isCompact_Gr8Pi31 : IsCompact Gr8Pi31 := by
  have heq : Gr8Pi31 = Gr8 ∩ {P : Mat33 | P (Fin.last 32) (Fin.last 32) = 0} := by
    ext P; exact mem_Gr8Pi31_iff P
  rw [heq]
  refine isCompact_Gr8.inter_right ?_
  exact isClosed_eq
    ((continuous_apply (Fin.last 32)).comp (continuous_apply (Fin.last 32)))
    continuous_const

theorem isClosed_Gr8Pi31 : IsClosed Gr8Pi31 :=
  isCompact_Gr8Pi31.isClosed

lemma pmap_projOfFrame : PMap projOfFrame := by
  refine pmap_pi fun r => pmap_real_pi fun c => ?_
  unfold projOfFrame
  refine IsPoly.sum Finset.univ fun i _ => ?_
  have hFir : IsPoly (fun F : Fin 8 → E32 => F i r) :=
    ((PMap.proj r).comp (PMap.proj i)).scalar
  have hFic : IsPoly (fun F : Fin 8 → E32 => F i c) :=
    ((PMap.proj c).comp (PMap.proj i)).scalar
  exact hFir.mul hFic

theorem semi_stiefel8 : Semi (fun F : Fin 8 → E32 => IsFrame8 F) := by
  unfold IsFrame8
  refine Semi.all_finite fun i => Semi.all_finite fun j => ?_
  have hdot : IsPoly (fun F : Fin 8 → E32 => dot33 (F i) (F j)) := by
    unfold dot33
    refine IsPoly.sum Finset.univ fun k _ => ?_
    exact (((PMap.proj k).comp (PMap.proj i)).scalar).mul
      (((PMap.proj k).comp (PMap.proj j)).scalar)
  exact hdot.eq (IsPoly.const (if i = j then 1 else 0))

theorem semi_Gr8 : Semi (fun P : Mat33 => P ∈ Gr8) :=
  semi_image semi_stiefel8 pmap_projOfFrame

theorem semi_Gr8Pi31 : Semi (fun P : Mat33 => P ∈ Gr8Pi31) := by
  refine (semi_Gr8.and ((isPoly_mat_entry (Fin.last 32) (Fin.last 32)).zero)).congr ?_
  intro P
  exact (mem_Gr8Pi31_iff P).symm

/-! ### Part IV: Actual Final 8-Spaces of 6-Product Histories A, B, C & Closures -/

/-- Orthogonal projector associated to an 8-dimensional polynomial subspace `W ⊆ Π₃₂`. -/
def projOfPolySpace (W : MultiplicationBudget.Space ℝ) : Mat33 :=
  projOfSubspace8 (Submodule.map polyToE32 W)

/-- The 8 ordered monic gate polynomials `(1, X, a, b, c, d, pair.1, pair.2)` of `Rank32.wire s p X`. -/
def wirePolyBasis35 (s : Rank32.Shape) (p : Fin 35 → ℝ) : Fin 8 → ℝ[X] :=
  let a : ℝ[X] := X * X
  let b : ℝ[X] := (a + C (p 0) * X) * (a + C (p 1) * X)
  let c : ℝ[X] := (b + C (p 2) * X + C (p 3) * a) * (b + C (p 4) * X + C (p 5) * a)
  let d : ℝ[X] := (b + C (p 6) * X + C (p 7) * a) * (c + C (p 8) * X + C (p 9) * a + C (p 10) * b)
  let pair : ℝ[X] × ℝ[X] := match s with
    | .square16 =>
      let e := (b + C (p 11) * X + C (p 12) * a) *
        (d + C (p 13) * X + C (p 14) * a + C (p 15) * b + C (p 16) * c)
      (e, (e + C (p 17) * X + C (p 18) * a + C (p 19) * b + C (p 20) * c + C (p 21) * d) *
          (e + C (p 22) * X + C (p 23) * a + C (p 24) * b + C (p 25) * c + C (p 26) * d))
    | .product20 =>
      let e := (c + C (p 11) * X + C (p 12) * a + C (p 13) * b) *
        (d + C (p 14) * X + C (p 15) * a + C (p 16) * b + C (p 17) * c)
      (e, (d + C (p 18) * X + C (p 19) * a + C (p 20) * b + C (p 21) * c) *
          (e + C (p 22) * X + C (p 23) * a + C (p 24) * b + C (p 25) * c + C (p 26) * d))
    | .product24 =>
      let e := (d + C (p 11) * X + C (p 12) * a + C (p 13) * b + C (p 14) * c) *
        (d + C (p 15) * X + C (p 16) * a + C (p 17) * b + C (p 18) * c)
      (e, (c + C (p 19) * X + C (p 20) * a + C (p 21) * b) *
          (e + C (p 22) * X + C (p 23) * a + C (p 24) * b + C (p 25) * c + C (p 26) * d))
  ![1, X, a, b, c, d, pair.1, pair.2]

/-- Embedding `Fin 27 → ℝ` into `Fin 35 → ℝ` with canonical first-gate constant `p 1 = 0`
and zero readout tail `p 27..34 = 0`. -/
def padGate27 (v : Fin 27 → ℝ) (i : Fin 35) : ℝ :=
  if i.val = 0 then v 0
  else if i.val = 1 then 0
  else if h2 : i.val < 27 then v ⟨i.val, h2⟩
  else 0

/-- Coefficient-vector 8-tuple in `E32` of `wirePolyBasis35 s p`. -/
def wireBasis35 (s : Rank32.Shape) (p : Fin 35 → ℝ) : Fin 8 → E32 :=
  fun i => polyToE32 (wirePolyBasis35 s p i)

/-- Coefficient-vector 8-tuple in `E32` of the 26-parameter (`p 1 = 0`) gate parameterization. -/
def wireBasis8 (s : Rank32.Shape) (v : Fin 27 → ℝ) : Fin 8 → E32 :=
  wireBasis35 s (padGate27 v)

/-- Degree sequence `(0, 1, 2, 4, 8, 12, 16/20/24, 32)` of `wirePolyBasis35 s`. -/
def wirePivotDeg (s : Rank32.Shape) : Fin 8 → ℕ :=
  match s with
  | .square16  => ![0, 1, 2, 4, 8, 12, 16, 32]
  | .product20 => ![0, 1, 2, 4, 8, 12, 20, 32]
  | .product24 => ![0, 1, 2, 4, 8, 12, 24, 32]

private lemma addRow_span_cons {U : MultiplicationBudget.Space ℝ} {q : ℝ[X]} {S : Set ℝ[X]}
    (hU : U = Submodule.span ℝ S) :
    ABCCommon.addRow U q = Submodule.span ℝ (insert q S) := by
  unfold ABCCommon.addRow
  rw [hU, Submodule.span_insert]
  exact sup_comm _ _

lemma wirePolyBasis35_span_A (p : Fin 35 → ℝ) :
    Submodule.span ℝ (Set.range (wirePolyBasis35 .square16 p)) =
      (AScalar.parse p).head.rows := by
  let a : ℝ[X] := X * X
  let b : ℝ[X] := (a + C (p 0) * X) * (a + C (p 1) * X)
  let c : ℝ[X] := (b + C (p 2) * X + C (p 3) * a) * (b + C (p 4) * X + C (p 5) * a)
  let d : ℝ[X] := (b + C (p 6) * X + C (p 7) * a) * (c + C (p 8) * X + C (p 9) * a + C (p 10) * b)
  let e : ℝ[X] := (b + C (p 11) * X + C (p 12) * a) *
    (d + C (p 13) * X + C (p 14) * a + C (p 15) * b + C (p 16) * c)
  let f : ℝ[X] := (e + C (p 17) * X + C (p 18) * a + C (p 19) * b + C (p 20) * c + C (p 21) * d) *
    (e + C (p 22) * X + C (p 23) * a + C (p 24) * b + C (p 25) * c + C (p 26) * d)
  have hhead : (AScalar.parse p).head.rows =
      ABCCommon.addRow (ABCCommon.addRow (ABCCommon.addRow (ABCCommon.addRow
        (ABCCommon.addRow (ABCCommon.addRow (inputs ℝ) a) b) c) d) e) f := by
    dsimp [AScalar.parse, AScalar.Wiring.head, AScalar.low32, AScalar.low16,
      AScalar.low12, AScalar.low8, AScalar.low4, AScalar.low2,
      AScalar.Pivot.gate, AScalar.Pivot.rows, AScalar.Pivot.atHead,
      AScalar.Pivot.all, AScalar.Slots.next, AScalar.first]
  rw [hhead]
  have h0 : inputs ℝ = Submodule.span ℝ ({(1 : ℝ[X]), X} : Set ℝ[X]) := rfl
  rw [addRow_span_cons (addRow_span_cons (addRow_span_cons
    (addRow_span_cons (addRow_span_cons (addRow_span_cons h0)))))]
  congr 1
  ext q
  simp only [wirePolyBasis35, Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp [a, b, c, d, e, f]
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨7, rfl⟩
    · exact ⟨6, rfl⟩
    · exact ⟨5, rfl⟩
    · exact ⟨4, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

lemma wirePolyBasis35_span_B (p : Fin 35 → ℝ) :
    Submodule.span ℝ (Set.range (wirePolyBasis35 .product20 p)) =
      (BCWire.B.parse p).head.rows := by
  let a : ℝ[X] := X * X
  let b : ℝ[X] := (a + C (p 0) * X) * (a + C (p 1) * X)
  let c : ℝ[X] := (b + C (p 2) * X + C (p 3) * a) * (b + C (p 4) * X + C (p 5) * a)
  let d : ℝ[X] := (b + C (p 6) * X + C (p 7) * a) * (c + C (p 8) * X + C (p 9) * a + C (p 10) * b)
  let e : ℝ[X] := (c + C (p 11) * X + C (p 12) * a + C (p 13) * b) *
    (d + C (p 14) * X + C (p 15) * a + C (p 16) * b + C (p 17) * c)
  let f : ℝ[X] := (d + C (p 18) * X + C (p 19) * a + C (p 20) * b + C (p 21) * c) *
    (e + C (p 22) * X + C (p 23) * a + C (p 24) * b + C (p 25) * c + C (p 26) * d)
  have hhead : (BCWire.B.parse p).head.rows =
      ABCCommon.addRow (ABCCommon.addRow (ABCCommon.addRow (ABCCommon.addRow
        (ABCCommon.addRow (ABCCommon.addRow (inputs ℝ) a) b) c) d) e) f := by
    dsimp [BCWire.B.parse, BCWire.B.Wire.head, BCWire.B.sixth, BCWire.B.fifth,
      BCWire.Prefix.twelve, BCWire.Prefix.eight,
      AScalar.low12, AScalar.low8, AScalar.low4, AScalar.low2,
      AScalar.Pivot.gate, AScalar.Pivot.rows, AScalar.Pivot.atHead,
      AScalar.Pivot.all, AScalar.Slots.next, AScalar.first]
  rw [hhead]
  have h0 : inputs ℝ = Submodule.span ℝ ({(1 : ℝ[X]), X} : Set ℝ[X]) := rfl
  rw [addRow_span_cons (addRow_span_cons (addRow_span_cons
    (addRow_span_cons (addRow_span_cons (addRow_span_cons h0)))))]
  congr 1
  ext q
  simp only [wirePolyBasis35, Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp [a, b, c, d, e, f]
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨7, rfl⟩
    · exact ⟨6, rfl⟩
    · exact ⟨5, rfl⟩
    · exact ⟨4, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

lemma wirePolyBasis35_span_C (p : Fin 35 → ℝ) :
    Submodule.span ℝ (Set.range (wirePolyBasis35 .product24 p)) =
      (BCWire.C.parse p).head.rows := by
  let a : ℝ[X] := X * X
  let b : ℝ[X] := (a + C (p 0) * X) * (a + C (p 1) * X)
  let c : ℝ[X] := (b + C (p 2) * X + C (p 3) * a) * (b + C (p 4) * X + C (p 5) * a)
  let d : ℝ[X] := (b + C (p 6) * X + C (p 7) * a) * (c + C (p 8) * X + C (p 9) * a + C (p 10) * b)
  let e : ℝ[X] := (d + C (p 11) * X + C (p 12) * a + C (p 13) * b + C (p 14) * c) *
    (d + C (p 15) * X + C (p 16) * a + C (p 17) * b + C (p 18) * c)
  let f : ℝ[X] := (c + C (p 19) * X + C (p 20) * a + C (p 21) * b) *
    (e + C (p 22) * X + C (p 23) * a + C (p 24) * b + C (p 25) * c + C (p 26) * d)
  have hhead : (BCWire.C.parse p).head.rows =
      ABCCommon.addRow (ABCCommon.addRow (ABCCommon.addRow (ABCCommon.addRow
        (ABCCommon.addRow (ABCCommon.addRow (inputs ℝ) a) b) c) d) e) f := by
    dsimp [BCWire.C.parse, BCWire.C.Wire.head, BCWire.C.sixth, BCWire.C.fifth,
      BCWire.Prefix.twelve, BCWire.Prefix.eight,
      AScalar.low12, AScalar.low8, AScalar.low4, AScalar.low2,
      AScalar.Pivot.gate, AScalar.Pivot.rows, AScalar.Pivot.atHead,
      AScalar.Pivot.all, AScalar.Slots.next, AScalar.first]
  rw [hhead]
  have h0 : inputs ℝ = Submodule.span ℝ ({(1 : ℝ[X]), X} : Set ℝ[X]) := rfl
  rw [addRow_span_cons (addRow_span_cons (addRow_span_cons
    (addRow_span_cons (addRow_span_cons (addRow_span_cons h0)))))]
  congr 1
  ext q
  simp only [wirePolyBasis35, Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp [a, b, c, d, e, f]
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨7, rfl⟩
    · exact ⟨6, rfl⟩
    · exact ⟨5, rfl⟩
    · exact ⟨4, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

private lemma top_cap_coeff {m : ℕ} {P : ℝ[X]} (h : MeanPair.Top m P) :
    HasCap m P ∧ P.coeff m = 1 := by
  refine ⟨fun k hk => coeff_eq_zero_of_natDegree_lt (h.degree.le.trans_lt hk), h.coeff⟩

lemma wirePolyBasis35_triangular (s : Rank32.Shape) (p : Fin 35 → ℝ) :
    StrictMono (wirePivotDeg s) ∧
      (∀ i : Fin 8, wirePivotDeg s i ≤ 32) ∧
      ∀ i : Fin 8, HasCap (wirePivotDeg s i) (wirePolyBasis35 s p i) ∧
        (wirePolyBasis35 s p i).coeff (wirePivotDeg s i) = 1 := by
  have hmono : StrictMono (wirePivotDeg s) := by
    intro i j hij
    cases s <;> fin_cases i <;> fin_cases j <;> simp [wirePivotDeg] at hij ⊢
  have hle32 : ∀ i : Fin 8, wirePivotDeg s i ≤ 32 := by
    intro i
    cases s <;> fin_cases i <;> decide
  refine ⟨hmono, hle32, fun i => ?_⟩
  have h0 : HasCap 0 (1 : ℝ[X]) ∧ (1 : ℝ[X]).coeff 0 = 1 := ⟨hasCap_one, by simp⟩
  have h1 : HasCap 1 (X : ℝ[X]) ∧ (X : ℝ[X]).coeff 1 = 1 := ⟨hasCap_X, by simp⟩
  have ha_top : MeanPair.Top 2 (X * X : ℝ[X]) := AScalar.low2.high
  let x4 := AScalar.low4 (p 0, p 1)
  have hb_eq : wirePolyBasis35 s p 3 = x4.P := by
    cases s <;>
      dsimp [wirePolyBasis35, x4, AScalar.low4, AScalar.low2, AScalar.Pivot.gate,
        AScalar.Pivot.atHead, AScalar.first]
  let x8 := AScalar.low8 (p 0, p 1) (p 2, p 3) (p 4, p 5)
  have hc_eq : wirePolyBasis35 s p 4 = x8.P := by
    cases s <;>
      dsimp [wirePolyBasis35, x8, AScalar.low8, AScalar.low4, AScalar.low2,
        AScalar.Pivot.gate, AScalar.Pivot.atHead, AScalar.Pivot.all,
        AScalar.Slots.next, AScalar.first]
  let x12 := AScalar.low12 (p 0, p 1) (p 2, p 3) (p 4, p 5) (p 6, p 7) ((p 8, p 9), p 10)
  have hd_eq : wirePolyBasis35 s p 5 = x12.P := by
    cases s <;>
      dsimp [wirePolyBasis35, x12, AScalar.low12, AScalar.low8, AScalar.low4, AScalar.low2,
        AScalar.Pivot.gate, AScalar.Pivot.atHead, AScalar.Pivot.all,
        AScalar.Slots.next, AScalar.first]
  fin_cases i
  · cases s <;> simpa [wirePivotDeg, wirePolyBasis35] using h0
  · cases s <;> simpa [wirePivotDeg, wirePolyBasis35] using h1
  · cases s <;> simpa [wirePivotDeg, wirePolyBasis35] using top_cap_coeff ha_top
  · have hb := top_cap_coeff x4.high
    rw [← hb_eq] at hb
    cases s <;> simpa [wirePivotDeg] using hb
  · have hc := top_cap_coeff x8.high
    rw [← hc_eq] at hc
    cases s <;> simpa [wirePivotDeg] using hc
  · have hd := top_cap_coeff x12.high
    rw [← hd_eq] at hd
    cases s <;> simpa [wirePivotDeg] using hd
  · change HasCap (wirePivotDeg s 6) (wirePolyBasis35 s p 6) ∧
      (wirePolyBasis35 s p 6).coeff (wirePivotDeg s 6) = 1
    cases s with
    | square16 =>
      let y16 := AScalar.low16 (p 0, p 1) (p 2, p 3) (p 4, p 5) (p 6, p 7)
        ((p 8, p 9), p 10) (p 11, p 12) (((p 13, p 14), p 15), p 16)
      have hy : wirePolyBasis35 .square16 p 6 = y16.P := by
        dsimp [wirePolyBasis35, y16, AScalar.low16, AScalar.low12, AScalar.low8,
          AScalar.low4, AScalar.low2, AScalar.Pivot.gate, AScalar.Pivot.atHead,
          AScalar.Pivot.all, AScalar.Slots.next, AScalar.first]
      rw [hy]; simpa [wirePivotDeg] using top_cap_coeff y16.high
    | product20 =>
      let y20 := BCWire.B.fifth ⟨(p 0, p 1), (p 2, p 3), (p 4, p 5), (p 6, p 7), ((p 8, p 9), p 10)⟩
        ((p 11, p 12), p 13) (((p 14, p 15), p 16), p 17)
      have hy : wirePolyBasis35 .product20 p 6 = y20.P := by
        dsimp [wirePolyBasis35, y20, BCWire.B.fifth, BCWire.Prefix.twelve, BCWire.Prefix.eight,
          AScalar.low12, AScalar.low8, AScalar.low4, AScalar.low2,
          AScalar.Pivot.gate, AScalar.Pivot.atHead, AScalar.Pivot.all,
          AScalar.Slots.next, AScalar.first]
      rw [hy]; simpa [wirePivotDeg] using top_cap_coeff y20.high
    | product24 =>
      let y24 := BCWire.C.fifth ⟨(p 0, p 1), (p 2, p 3), (p 4, p 5), (p 6, p 7), ((p 8, p 9), p 10)⟩
        (((p 11, p 12), p 13), p 14) (((p 15, p 16), p 17), p 18)
      have hy : wirePolyBasis35 .product24 p 6 = y24.P := by
        dsimp [wirePolyBasis35, y24, BCWire.C.fifth, BCWire.Prefix.twelve, BCWire.Prefix.eight,
          AScalar.low12, AScalar.low8, AScalar.low4, AScalar.low2,
          AScalar.Pivot.gate, AScalar.Pivot.atHead, AScalar.Pivot.all,
          AScalar.Slots.next, AScalar.first]
      rw [hy]; simpa [wirePivotDeg] using top_cap_coeff y24.high
  · change HasCap (wirePivotDeg s 7) (wirePolyBasis35 s p 7) ∧
      (wirePolyBasis35 s p 7).coeff (wirePivotDeg s 7) = 1
    cases s with
    | square16 =>
      have hf : wirePolyBasis35 .square16 p 7 = (AScalar.parse p).head.P := by
        dsimp [wirePolyBasis35, AScalar.parse, AScalar.Wiring.head, AScalar.low32,
          AScalar.low16, AScalar.low12, AScalar.low8, AScalar.low4, AScalar.low2,
          AScalar.Pivot.gate, AScalar.Pivot.atHead, AScalar.Pivot.all,
          AScalar.Slots.next, AScalar.first]
      rw [hf]; simpa [wirePivotDeg] using top_cap_coeff (AScalar.parse p).head.high
    | product20 =>
      have hf : wirePolyBasis35 .product20 p 7 = (BCWire.B.parse p).head.P := by
        dsimp [wirePolyBasis35, BCWire.B.parse, BCWire.B.Wire.head, BCWire.B.sixth,
          BCWire.B.fifth, BCWire.Prefix.twelve, BCWire.Prefix.eight,
          AScalar.low12, AScalar.low8, AScalar.low4, AScalar.low2,
          AScalar.Pivot.gate, AScalar.Pivot.atHead, AScalar.Pivot.all,
          AScalar.Slots.next, AScalar.first]
      rw [hf]; simpa [wirePivotDeg] using top_cap_coeff (BCWire.B.parse p).head.high
    | product24 =>
      have hf : wirePolyBasis35 .product24 p 7 = (BCWire.C.parse p).head.P := by
        dsimp [wirePolyBasis35, BCWire.C.parse, BCWire.C.Wire.head, BCWire.C.sixth,
          BCWire.C.fifth, BCWire.Prefix.twelve, BCWire.Prefix.eight,
          AScalar.low12, AScalar.low8, AScalar.low4, AScalar.low2,
          AScalar.Pivot.gate, AScalar.Pivot.atHead, AScalar.Pivot.all,
          AScalar.Slots.next, AScalar.first]
      rw [hf]; simpa [wirePivotDeg] using top_cap_coeff (BCWire.C.parse p).head.high

/-- Strict degree triangularity forces `wireBasis35 s p` to be linearly independent in `E32`
for **every** parameter vector `p : Fin 35 → ℝ` (with zero guard restrictions). -/
theorem linearIndependent_wireBasis35 (s : Rank32.Shape) (p : Fin 35 → ℝ) :
    LinearIndependent ℝ (wireBasis35 s p) := by
  obtain ⟨hmono, hle32, htri⟩ := wirePolyBasis35_triangular s p
  rw [Fintype.linearIndependent_iff]
  intro c hc
  suffices hall : ∀ m : ℕ, m < 8 → ∀ idx : Fin 8, 7 - m ≤ idx.val → c idx = 0 by
    intro i
    exact hall 7 (by decide) i (by omega)
  intro m
  induction m with
  | zero =>
    intro _ idx hidx
    have h7 : idx = 7 := Fin.ext (by omega)
    subst h7
    let d7 : Fin 33 := ⟨wirePivotDeg s 7, Nat.lt_succ_of_le (hle32 7)⟩
    have hd := congrFun hc d7
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      wireBasis35, polyToE32, LinearMap.coe_mk, AddHom.coe_mk] at hd
    rw [Finset.sum_eq_single (7 : Fin 8)] at hd
    · dsimp [d7] at hd
      rw [(htri 7).2, mul_one] at hd
      exact hd
    · intro j _ hj7
      have hj_lt : j < 7 := lt_of_le_of_ne (Fin.le_last j) hj7
      have hdeg_lt : wirePivotDeg s j < wirePivotDeg s 7 := hmono hj_lt
      dsimp [d7]
      rw [(htri j).1 (wirePivotDeg s 7) hdeg_lt, mul_zero]
    · intro hnot; exact (hnot (Finset.mem_univ 7)).elim
  | succ m ih =>
    intro hm1 idx hidx
    by_cases hgt : 7 - m ≤ idx.val
    · exact ih (by omega) idx hgt
    · have heq_idx : idx.val = 7 - (m + 1) := by omega
      let d_idx : Fin 33 := ⟨wirePivotDeg s idx, Nat.lt_succ_of_le (hle32 idx)⟩
      have hd := congrFun hc d_idx
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        wireBasis35, polyToE32, LinearMap.coe_mk, AddHom.coe_mk] at hd
      rw [Finset.sum_eq_single idx] at hd
      · dsimp [d_idx] at hd
        rw [(htri idx).2, mul_one] at hd
        exact hd
      · intro j _ hj_ne
        rcases lt_trichotomy j.val idx.val with hlt | hval_eq | hgt_j
        · have hdeg_lt : wirePivotDeg s j < wirePivotDeg s idx := hmono hlt
          dsimp [d_idx]
          rw [(htri j).1 (wirePivotDeg s idx) hdeg_lt, mul_zero]
        · exact (hj_ne (Fin.ext hval_eq)).elim
        · have hhi : 7 - m ≤ j.val := by omega
          rw [ih (by omega) j hhi, zero_mul]
      · intro hnot; exact (hnot (Finset.mem_univ idx)).elim

theorem linearIndependent_wireBasis8 (s : Rank32.Shape) (v : Fin 27 → ℝ) :
    LinearIndependent ℝ (wireBasis8 s v) :=
  linearIndependent_wireBasis35 s (padGate27 v)

/-- Actual final 8-spaces of history A (`(12, 4, 16)` then `(16, 16, 32)`), defined directly
from `AScalar.Wiring.head.rows` (`DROP-FLAG` lines 6 & 14–16). -/
def ActualSpacesA : Set Mat33 :=
  {P | ∃ x : AScalar.Wiring, x.x.2 = 0 ∧ P = projOfPolySpace x.head.rows}

/-- Actual final 8-spaces of history B (`(12, 8, 20)` then `(20, 12, 32)`), defined directly
from `BCWire.B.Wire.head.rows` (`DROP-FLAG` line 7, `DROP-B` §1). -/
def ActualSpacesB : Set Mat33 :=
  {P | ∃ w : BCWire.B.Wire, w.p.x.2 = 0 ∧ P = projOfPolySpace w.head.rows}

/-- Actual final 8-spaces of history C (`(12, 12, 24)` then `(24, 8, 32)`), defined directly
from `BCWire.C.Wire.head.rows` (`DROP-FLAG` lines 7–8, `DROP-UNION` §2). -/
def ActualSpacesC : Set Mat33 :=
  {P | ∃ w : BCWire.C.Wire, w.p.x.2 = 0 ∧ P = projOfPolySpace w.head.rows}

/-- Grassmannian closure `Ω_A ⊆ Gr₈(Π₃₂)` of the actual final 8-spaces of history A. -/
def OmegaA : Set Mat33 := closure ActualSpacesA

/-- Grassmannian closure `Ω_B ⊆ Gr₈(Π₃₂)` of the actual final 8-spaces of history B. -/
def OmegaB : Set Mat33 := closure ActualSpacesB

/-- Grassmannian closure `Ω_C ⊆ Gr₈(Π₃₂)` of the actual final 8-spaces of history C. -/
def OmegaC : Set Mat33 := closure ActualSpacesC

/-- Compact union `Ω = Ω_A ∪ Ω_B ∪ Ω_C ⊆ Gr₈(Π₃₂)` of the three dominant histories (`DROP-UNION`). -/
def OmegaUnion : Set Mat33 := OmegaA ∪ OmegaB ∪ OmegaC

/-- Degree-drop loci `D_* = Ω_* ∩ Gr₈(Π₃₁)`. -/
def DropLocusA : Set Mat33 := OmegaA ∩ Gr8Pi31
def DropLocusB : Set Mat33 := OmegaB ∩ Gr8Pi31
def DropLocusC : Set Mat33 := OmegaC ∩ Gr8Pi31
def DropLocusUnion : Set Mat33 := OmegaUnion ∩ Gr8Pi31

/-- Tautological orthonormal 8-frame bundles `Ω_hat_* ⊆ V₈(Π₃₂)` (`DROP-FLAG` §2 & §5). -/
def OmegaHatA : Set (Fin 8 → E32) := {F | IsFrame8 F ∧ projOfFrame F ∈ OmegaA}
def OmegaHatB : Set (Fin 8 → E32) := {F | IsFrame8 F ∧ projOfFrame F ∈ OmegaB}
def OmegaHatC : Set (Fin 8 → E32) := {F | IsFrame8 F ∧ projOfFrame F ∈ OmegaC}
def OmegaHatUnion : Set (Fin 8 → E32) := {F | IsFrame8 F ∧ projOfFrame F ∈ OmegaUnion}

lemma projOfPolySpace_wire35_A (p : Fin 35 → ℝ) :
    projOfPolySpace (AScalar.parse p).head.rows =
      projOfFrame (gramSchmidt8 (wireBasis35 .square16 p)) := by
  unfold projOfPolySpace
  rw [← wirePolyBasis35_span_A p, Submodule.map_span, ← Set.range_comp]
  exact projOfSubspace8_eq_of_basis (linearIndependent_wireBasis35 .square16 p) rfl

lemma projOfPolySpace_wire35_B (p : Fin 35 → ℝ) :
    projOfPolySpace (BCWire.B.parse p).head.rows =
      projOfFrame (gramSchmidt8 (wireBasis35 .product20 p)) := by
  unfold projOfPolySpace
  rw [← wirePolyBasis35_span_B p, Submodule.map_span, ← Set.range_comp]
  exact projOfSubspace8_eq_of_basis (linearIndependent_wireBasis35 .product20 p) rfl

lemma projOfPolySpace_wire35_C (p : Fin 35 → ℝ) :
    projOfPolySpace (BCWire.C.parse p).head.rows =
      projOfFrame (gramSchmidt8 (wireBasis35 .product24 p)) := by
  unfold projOfPolySpace
  rw [← wirePolyBasis35_span_C p, Submodule.map_span, ← Set.range_comp]
  exact projOfSubspace8_eq_of_basis (linearIndependent_wireBasis35 .product24 p) rfl

/-- Unrestricted `AScalar.Wiring` (even with `x.x.2 ≠ 0`) produces the exact same family of
actual 8-spaces `ActualSpacesA`. -/
theorem projOfPolySpace_wiring_mem_ActualSpacesA (x₀ : AScalar.Wiring) :
    projOfPolySpace x₀.head.rows ∈ ActualSpacesA := by
  have hrun := AScalar.low8_grow x₀.x x₀.l x₀.r
  have h4 := AScalar.low12_via x₀.x x₀.l x₀.r x₀.u x₀.v
  have h5 := AScalar.low16_via x₀.x x₀.l x₀.r x₀.u x₀.v x₀.s x₀.t
  let y₀ := AScalar.low16 x₀.x x₀.l x₀.r x₀.u x₀.v x₀.s x₀.t
  have h6 : ABCCommon.Via y₀.rows 16 16 x₀.head.rows := y₀.via y₀ le_rfl x₀.j x₀.i
  obtain ⟨a, l, r, hU⟩ := AScalar.recover8 hrun h4
  rw [hU] at h4
  obtain ⟨u, v, hV⟩ := AScalar.recover12 (a, 0) l r h4
  rw [hV] at h5
  obtain ⟨s, t, hW⟩ := AScalar.recover16 (a, 0) l r u v h5
  change ABCCommon.Via y₀.rows 16 16 x₀.head.rows at h6
  rw [hW] at h6
  let y := AScalar.low16 (a, 0) l r u v s t
  obtain ⟨j, i, hY⟩ := y.inverse y (fun _ h _ => h) h6
  refine ⟨⟨(a, 0), l, r, u, v, s, t, i, j, 0, ((((((0, 0), 0), 0), 0), 0), 0)⟩, rfl, ?_⟩
  exact congrArg projOfPolySpace hY

/-- Unrestricted `BCWire.B.Wire` (even with `w.p.x.2 ≠ 0`) produces `ActualSpacesB`. -/
theorem projOfPolySpace_bwire_mem_ActualSpacesB (w₀ : BCWire.B.Wire) :
    projOfPolySpace w₀.head.rows ∈ ActualSpacesB := by
  have hstage : BCScalar.Stage .B w₀.p.eight.rows w₀.p.twelve.rows
      (BCWire.B.fifth w₀.p w₀.s w₀.t).rows :=
    ⟨w₀.p.grow, w₀.p.four, w₀.p.twelve.via w₀.p.eight le_sup_left w₀.t w₀.s⟩
  have hl : ABCCommon.Via (BCWire.B.fifth w₀.p w₀.s w₀.t).rows 20 12 w₀.head.rows :=
    (BCWire.B.fifth w₀.p w₀.s w₀.t).via w₀.p.twelve le_sup_left w₀.j w₀.i
  obtain ⟨p, hp, hW⟩ := BCWire.recover_prefix hstage
  have h5 := hstage.five
  rw [hW] at h5
  obtain ⟨t, s, hY⟩ := p.twelve.inverse p.eight
    (fun _ hg dg => p.twelve.drop hg (by change _ = 8 at dg; omega)) h5
  rw [hY] at hl
  let y := BCWire.B.fifth p s t
  obtain ⟨j, i, hZ⟩ := y.inverse p.twelve (fun _ hg dg => y.drop hg (by omega)) hl
  refine ⟨⟨p, s, t, i, j, 0, ((((((0, 0), 0), 0), 0), 0), 0)⟩, hp, ?_⟩
  exact congrArg projOfPolySpace hZ

/-- Unrestricted `BCWire.C.Wire` (even with `w.p.x.2 ≠ 0`) produces `ActualSpacesC`. -/
theorem projOfPolySpace_cwire_mem_ActualSpacesC (w₀ : BCWire.C.Wire) :
    projOfPolySpace w₀.head.rows ∈ ActualSpacesC := by
  have hstage : BCScalar.Stage .C w₀.p.eight.rows w₀.p.twelve.rows
      (BCWire.C.fifth w₀.p w₀.s w₀.t).rows :=
    ⟨w₀.p.grow, w₀.p.four, w₀.p.twelve.via w₀.p.twelve le_rfl w₀.t w₀.s⟩
  have hl : ABCCommon.Via (BCWire.C.fifth w₀.p w₀.s w₀.t).rows 24 8 w₀.head.rows :=
    (BCWire.C.fifth w₀.p w₀.s w₀.t).via w₀.p.eight (le_trans le_sup_left le_sup_left) w₀.j w₀.i
  obtain ⟨p, hp, hW⟩ := BCWire.recover_prefix hstage
  have h5 := hstage.five
  rw [hW] at h5
  obtain ⟨t, s, hY⟩ := p.twelve.inverse p.twelve (fun _ hg _ => hg) h5
  rw [hY] at hl
  let y := BCWire.C.fifth p s t
  obtain ⟨j, i, hZ⟩ := y.inverse p.eight
    (fun _ hg dg => p.twelve.drop (y.drop hg (by omega)) (by omega)) hl
  refine ⟨⟨p, s, t, i, j, 0, ((((((0, 0), 0), 0), 0), 0), 0)⟩, hp, ?_⟩
  exact congrArg projOfPolySpace hZ

/-- Polynomial-quantifier characterization of `ActualSpacesA`, `ActualSpacesB`, `ActualSpacesC`
with zero square roots or divisions (`P ∈ Gr8 ∧ ∃ v : Fin 27 → ℝ, ∀ i, P (wireBasis8 s v i) = ...`). -/
theorem mem_ActualSpaces_iff_wireBasis8 (s : Rank32.Shape) (P : Mat33) :
    (match s with
     | .square16  => P ∈ ActualSpacesA
     | .product20 => P ∈ ActualSpacesB
     | .product24 => P ∈ ActualSpacesC) ↔
      P ∈ Gr8 ∧ ∃ v : Fin 27 → ℝ, ∀ i : Fin 8,
        matVec33 P (wireBasis8 s v i) = wireBasis8 s v i := by
  have htrunc : ∀ p : Fin 35 → ℝ, p 1 = 0 →
      wireBasis35 s p = wireBasis8 s (fun j : Fin 27 => p ⟨j.val, by omega⟩) := by
    intro p hp1
    funext i k
    let v : Fin 27 → ℝ := fun j => p ⟨j.val, by omega⟩
    have h27 : ∀ m : Fin 35, m.val < 27 → padGate27 v m = p m := by
      intro m hm
      unfold padGate27
      by_cases h0 : m.val = 0
      · have hm0 : m = 0 := Fin.ext h0; subst hm0; simp [v]
      · by_cases h1 : m.val = 1
        · have hm1 : m = 1 := Fin.ext h1; subst hm1; simp [hp1]
        · simp [h0, h1, hm, v]
    have hpoly : wirePolyBasis35 s (padGate27 v) i = wirePolyBasis35 s p i := by
      unfold wirePolyBasis35
      simp only [h27 0 (by decide), h27 1 (by decide), h27 2 (by decide), h27 3 (by decide),
        h27 4 (by decide), h27 5 (by decide), h27 6 (by decide), h27 7 (by decide),
        h27 8 (by decide), h27 9 (by decide), h27 10 (by decide), h27 11 (by decide),
        h27 12 (by decide), h27 13 (by decide), h27 14 (by decide), h27 15 (by decide),
        h27 16 (by decide), h27 17 (by decide), h27 18 (by decide), h27 19 (by decide),
        h27 20 (by decide), h27 21 (by decide), h27 22 (by decide), h27 23 (by decide),
        h27 24 (by decide), h27 25 (by decide), h27 26 (by decide)]
    change (polyToE32 (wirePolyBasis35 s p i)) k =
      (polyToE32 (wirePolyBasis35 s (padGate27 v) i)) k
    rw [hpoly]
  cases s with
  | square16 =>
    dsimp only []
    constructor
    · rintro ⟨x, hx0, rfl⟩
      let p := x.weights
      have hp1 : p 1 = 0 := hx0
      have hparse : AScalar.parse p = x := x.parse_weights
      rw [← hparse, projOfPolySpace_wire35_A p, htrunc p hp1]
      let v : Fin 27 → ℝ := fun j => p ⟨j.val, by omega⟩
      obtain ⟨hfr, hgs_span⟩ := span_gramSchmidt8 (linearIndependent_wireBasis8 .square16 v)
      refine ⟨⟨gramSchmidt8 (wireBasis8 .square16 v), hfr, rfl⟩, v, fun i => ?_⟩
      rw [← mem_subspaceOfProj_iff, subspaceOfProj_projOfFrame hfr, hgs_span]
      exact Submodule.subset_span ⟨i, rfl⟩
    · rintro ⟨hP, v, hfix⟩
      have heq := (eq_projOfFrame_gramSchmidt8_of_fixes hP
        (linearIndependent_wireBasis8 .square16 v) hfix).2
      rw [heq]
      change projOfFrame (gramSchmidt8 (wireBasis35 .square16 (padGate27 v))) ∈ ActualSpacesA
      rw [← projOfPolySpace_wire35_A (padGate27 v)]
      refine ⟨AScalar.parse (padGate27 v), ?_, rfl⟩
      simp [AScalar.parse, padGate27]
  | product20 =>
    dsimp only []
    constructor
    · rintro ⟨w, hw0, rfl⟩
      let p := w.weights
      have hp1 : p 1 = 0 := hw0
      have hparse : BCWire.B.parse p = w := w.parse_weights
      rw [← hparse, projOfPolySpace_wire35_B p, htrunc p hp1]
      let v : Fin 27 → ℝ := fun j => p ⟨j.val, by omega⟩
      obtain ⟨hfr, hgs_span⟩ := span_gramSchmidt8 (linearIndependent_wireBasis8 .product20 v)
      refine ⟨⟨gramSchmidt8 (wireBasis8 .product20 v), hfr, rfl⟩, v, fun i => ?_⟩
      rw [← mem_subspaceOfProj_iff, subspaceOfProj_projOfFrame hfr, hgs_span]
      exact Submodule.subset_span ⟨i, rfl⟩
    · rintro ⟨hP, v, hfix⟩
      have heq := (eq_projOfFrame_gramSchmidt8_of_fixes hP
        (linearIndependent_wireBasis8 .product20 v) hfix).2
      rw [heq]
      change projOfFrame (gramSchmidt8 (wireBasis35 .product20 (padGate27 v))) ∈ ActualSpacesB
      rw [← projOfPolySpace_wire35_B (padGate27 v)]
      refine ⟨BCWire.B.parse (padGate27 v), ?_, rfl⟩
      simp [BCWire.B.parse, padGate27]
  | product24 =>
    dsimp only []
    constructor
    · rintro ⟨w, hw0, rfl⟩
      let p := w.weights
      have hp1 : p 1 = 0 := hw0
      have hparse : BCWire.C.parse p = w := w.parse_weights
      rw [← hparse, projOfPolySpace_wire35_C p, htrunc p hp1]
      let v : Fin 27 → ℝ := fun j => p ⟨j.val, by omega⟩
      obtain ⟨hfr, hgs_span⟩ := span_gramSchmidt8 (linearIndependent_wireBasis8 .product24 v)
      refine ⟨⟨gramSchmidt8 (wireBasis8 .product24 v), hfr, rfl⟩, v, fun i => ?_⟩
      rw [← mem_subspaceOfProj_iff, subspaceOfProj_projOfFrame hfr, hgs_span]
      exact Submodule.subset_span ⟨i, rfl⟩
    · rintro ⟨hP, v, hfix⟩
      have heq := (eq_projOfFrame_gramSchmidt8_of_fixes hP
        (linearIndependent_wireBasis8 .product24 v) hfix).2
      rw [heq]
      change projOfFrame (gramSchmidt8 (wireBasis35 .product24 (padGate27 v))) ∈ ActualSpacesC
      rw [← projOfPolySpace_wire35_C (padGate27 v)]
      refine ⟨BCWire.C.parse (padGate27 v), ?_, rfl⟩
      simp [BCWire.C.parse, padGate27]

theorem ActualSpacesA_subset_Gr8 : ActualSpacesA ⊆ Gr8 :=
  fun P hP => ((mem_ActualSpaces_iff_wireBasis8 .square16 P).mp hP).1

theorem ActualSpacesB_subset_Gr8 : ActualSpacesB ⊆ Gr8 :=
  fun P hP => ((mem_ActualSpaces_iff_wireBasis8 .product20 P).mp hP).1

theorem ActualSpacesC_subset_Gr8 : ActualSpacesC ⊆ Gr8 :=
  fun P hP => ((mem_ActualSpaces_iff_wireBasis8 .product24 P).mp hP).1

theorem OmegaA_subset_Gr8 : OmegaA ⊆ Gr8 :=
  closure_minimal ActualSpacesA_subset_Gr8 isClosed_Gr8

theorem OmegaB_subset_Gr8 : OmegaB ⊆ Gr8 :=
  closure_minimal ActualSpacesB_subset_Gr8 isClosed_Gr8

theorem OmegaC_subset_Gr8 : OmegaC ⊆ Gr8 :=
  closure_minimal ActualSpacesC_subset_Gr8 isClosed_Gr8

theorem OmegaUnion_subset_Gr8 : OmegaUnion ⊆ Gr8 := by
  rintro P ((hP | hP) | hP)
  · exact OmegaA_subset_Gr8 hP
  · exact OmegaB_subset_Gr8 hP
  · exact OmegaC_subset_Gr8 hP

theorem isCompact_OmegaA : IsCompact OmegaA :=
  isCompact_Gr8.of_isClosed_subset isClosed_closure OmegaA_subset_Gr8

theorem isCompact_OmegaB : IsCompact OmegaB :=
  isCompact_Gr8.of_isClosed_subset isClosed_closure OmegaB_subset_Gr8

theorem isCompact_OmegaC : IsCompact OmegaC :=
  isCompact_Gr8.of_isClosed_subset isClosed_closure OmegaC_subset_Gr8

theorem isCompact_OmegaUnion : IsCompact OmegaUnion :=
  (isCompact_OmegaA.union isCompact_OmegaB).union isCompact_OmegaC

theorem isCompact_DropLocusA : IsCompact DropLocusA :=
  isCompact_OmegaA.inter_right isClosed_Gr8Pi31

theorem isCompact_DropLocusB : IsCompact DropLocusB :=
  isCompact_OmegaB.inter_right isClosed_Gr8Pi31

theorem isCompact_DropLocusC : IsCompact DropLocusC :=
  isCompact_OmegaC.inter_right isClosed_Gr8Pi31

theorem isCompact_DropLocusUnion : IsCompact DropLocusUnion :=
  isCompact_OmegaUnion.inter_right isClosed_Gr8Pi31

lemma pmap_padGate27 : PMap padGate27 := by
  refine pmap_real_pi fun i => ?_
  unfold padGate27
  by_cases h0 : i.val = 0
  · simp only [h0, ↓reduceIte]; exact isPoly_coord (0 : Fin 27)
  · by_cases h1 : i.val = 1
    · simp only [h1, ↓reduceIte]; exact IsPoly.const 0
    · by_cases h27 : i.val < 27
      · simp only [h0, h1, h27, ↓reduceIte, ↓reduceDIte]
        exact isPoly_coord (⟨i.val, h27⟩ : Fin 27)
      · simp only [h0, h1, h27, ↓reduceIte, ↓reduceDIte]
        exact IsPoly.const 0

lemma isPolyRows_wirePolyBasis35 (s : Rank32.Shape) (i : Fin 8) :
    IsPolyRows (fun p : Fin 35 → ℝ => wirePolyBasis35 s p i) := by
  have h1 : IsPolyRows (fun _ : Fin 35 → ℝ => (1 : ℝ[X])) := isPolyRows_const 1
  have hX : IsPolyRows (fun _ : Fin 35 → ℝ => (X : ℝ[X])) := isPolyRows_const X
  have ha : IsPolyRows (fun _ : Fin 35 → ℝ => (X * X : ℝ[X])) := isPolyRows_const (X * X)
  have hc_p : ∀ k : Fin 35, IsPolyRows (fun p : Fin 35 → ℝ => C (p k)) :=
    fun k => isPolyRows_C (isPoly_coord k)
  have hb : IsPolyRows (fun p : Fin 35 → ℝ =>
      (X * X + C (p 0) * X) * (X * X + C (p 1) * X)) :=
    isPolyRows_mul (isPolyRows_add ha (isPolyRows_mul (hc_p 0) hX))
      (isPolyRows_add ha (isPolyRows_mul (hc_p 1) hX))
  have hc : IsPolyRows (fun p : Fin 35 → ℝ =>
      ((X * X + C (p 0) * X) * (X * X + C (p 1) * X) + C (p 2) * X + C (p 3) * (X * X)) *
      ((X * X + C (p 0) * X) * (X * X + C (p 1) * X) + C (p 4) * X + C (p 5) * (X * X))) :=
    isPolyRows_mul
      (isPolyRows_add (isPolyRows_add hb (isPolyRows_mul (hc_p 2) hX)) (isPolyRows_mul (hc_p 3) ha))
      (isPolyRows_add (isPolyRows_add hb (isPolyRows_mul (hc_p 4) hX)) (isPolyRows_mul (hc_p 5) ha))
  let bF := fun p : Fin 35 → ℝ => (X * X + C (p 0) * X) * (X * X + C (p 1) * X)
  let cF := fun p : Fin 35 → ℝ =>
    (bF p + C (p 2) * X + C (p 3) * (X * X)) * (bF p + C (p 4) * X + C (p 5) * (X * X))
  let dF := fun p : Fin 35 → ℝ =>
    (bF p + C (p 6) * X + C (p 7) * (X * X)) *
    (cF p + C (p 8) * X + C (p 9) * (X * X) + C (p 10) * bF p)
  have hd : IsPolyRows dF :=
    isPolyRows_mul
      (isPolyRows_add (isPolyRows_add hb (isPolyRows_mul (hc_p 6) hX)) (isPolyRows_mul (hc_p 7) ha))
      (isPolyRows_add (isPolyRows_add (isPolyRows_add hc (isPolyRows_mul (hc_p 8) hX))
        (isPolyRows_mul (hc_p 9) ha)) (isPolyRows_mul (hc_p 10) hb))
  fin_cases i
  · cases s <;> exact h1
  · cases s <;> exact hX
  · cases s <;> exact ha
  · cases s <;> exact hb
  · cases s <;> exact hc
  · cases s <;> exact hd
  · cases s with
    | square16 =>
      exact isPolyRows_mul
        (isPolyRows_add (isPolyRows_add hb (isPolyRows_mul (hc_p 11) hX)) (isPolyRows_mul (hc_p 12) ha))
        (isPolyRows_add (isPolyRows_add (isPolyRows_add (isPolyRows_add hd (isPolyRows_mul (hc_p 13) hX))
          (isPolyRows_mul (hc_p 14) ha)) (isPolyRows_mul (hc_p 15) hb)) (isPolyRows_mul (hc_p 16) hc))
    | product20 =>
      exact isPolyRows_mul
        (isPolyRows_add (isPolyRows_add (isPolyRows_add hc (isPolyRows_mul (hc_p 11) hX))
          (isPolyRows_mul (hc_p 12) ha)) (isPolyRows_mul (hc_p 13) hb))
        (isPolyRows_add (isPolyRows_add (isPolyRows_add (isPolyRows_add hd (isPolyRows_mul (hc_p 14) hX))
          (isPolyRows_mul (hc_p 15) ha)) (isPolyRows_mul (hc_p 16) hb)) (isPolyRows_mul (hc_p 17) hc))
    | product24 =>
      exact isPolyRows_mul
        (isPolyRows_add (isPolyRows_add (isPolyRows_add (isPolyRows_add hd (isPolyRows_mul (hc_p 11) hX))
          (isPolyRows_mul (hc_p 12) ha)) (isPolyRows_mul (hc_p 13) hb)) (isPolyRows_mul (hc_p 14) hc))
        (isPolyRows_add (isPolyRows_add (isPolyRows_add (isPolyRows_add hd (isPolyRows_mul (hc_p 15) hX))
          (isPolyRows_mul (hc_p 16) ha)) (isPolyRows_mul (hc_p 17) hb)) (isPolyRows_mul (hc_p 18) hc))
  · cases s with
    | square16 =>
      have he16 := isPolyRows_mul
        (isPolyRows_add (isPolyRows_add hb (isPolyRows_mul (hc_p 11) hX)) (isPolyRows_mul (hc_p 12) ha))
        (isPolyRows_add (isPolyRows_add (isPolyRows_add (isPolyRows_add hd (isPolyRows_mul (hc_p 13) hX))
          (isPolyRows_mul (hc_p 14) ha)) (isPolyRows_mul (hc_p 15) hb)) (isPolyRows_mul (hc_p 16) hc))
      exact isPolyRows_mul
        (isPolyRows_add (isPolyRows_add (isPolyRows_add (isPolyRows_add (isPolyRows_add he16
          (isPolyRows_mul (hc_p 17) hX)) (isPolyRows_mul (hc_p 18) ha))
          (isPolyRows_mul (hc_p 19) hb)) (isPolyRows_mul (hc_p 20) hc)) (isPolyRows_mul (hc_p 21) hd))
        (isPolyRows_add (isPolyRows_add (isPolyRows_add (isPolyRows_add (isPolyRows_add he16
          (isPolyRows_mul (hc_p 22) hX)) (isPolyRows_mul (hc_p 23) ha))
          (isPolyRows_mul (hc_p 24) hb)) (isPolyRows_mul (hc_p 25) hc)) (isPolyRows_mul (hc_p 26) hd))
    | product20 =>
      have he20 := isPolyRows_mul
        (isPolyRows_add (isPolyRows_add (isPolyRows_add hc (isPolyRows_mul (hc_p 11) hX))
          (isPolyRows_mul (hc_p 12) ha)) (isPolyRows_mul (hc_p 13) hb))
        (isPolyRows_add (isPolyRows_add (isPolyRows_add (isPolyRows_add hd (isPolyRows_mul (hc_p 14) hX))
          (isPolyRows_mul (hc_p 15) ha)) (isPolyRows_mul (hc_p 16) hb)) (isPolyRows_mul (hc_p 17) hc))
      exact isPolyRows_mul
        (isPolyRows_add (isPolyRows_add (isPolyRows_add (isPolyRows_add hd (isPolyRows_mul (hc_p 18) hX))
          (isPolyRows_mul (hc_p 19) ha)) (isPolyRows_mul (hc_p 20) hb)) (isPolyRows_mul (hc_p 21) hc))
        (isPolyRows_add (isPolyRows_add (isPolyRows_add (isPolyRows_add (isPolyRows_add he20
          (isPolyRows_mul (hc_p 22) hX)) (isPolyRows_mul (hc_p 23) ha))
          (isPolyRows_mul (hc_p 24) hb)) (isPolyRows_mul (hc_p 25) hc)) (isPolyRows_mul (hc_p 26) hd))
    | product24 =>
      have he24 := isPolyRows_mul
        (isPolyRows_add (isPolyRows_add (isPolyRows_add (isPolyRows_add hd (isPolyRows_mul (hc_p 11) hX))
          (isPolyRows_mul (hc_p 12) ha)) (isPolyRows_mul (hc_p 13) hb)) (isPolyRows_mul (hc_p 14) hc))
        (isPolyRows_add (isPolyRows_add (isPolyRows_add (isPolyRows_add hd (isPolyRows_mul (hc_p 15) hX))
          (isPolyRows_mul (hc_p 16) ha)) (isPolyRows_mul (hc_p 17) hb)) (isPolyRows_mul (hc_p 18) hc))
      exact isPolyRows_mul
        (isPolyRows_add (isPolyRows_add (isPolyRows_add hc (isPolyRows_mul (hc_p 19) hX))
          (isPolyRows_mul (hc_p 20) ha)) (isPolyRows_mul (hc_p 21) hb))
        (isPolyRows_add (isPolyRows_add (isPolyRows_add (isPolyRows_add (isPolyRows_add he24
          (isPolyRows_mul (hc_p 22) hX)) (isPolyRows_mul (hc_p 23) ha))
          (isPolyRows_mul (hc_p 24) hb)) (isPolyRows_mul (hc_p 25) hc)) (isPolyRows_mul (hc_p 26) hd))

lemma pmap_wireBasis35 (s : Rank32.Shape) :
    PMap (wireBasis35 s) :=
  pmap_pi fun i => pmap_polyToE32_of_isPolyRows (isPolyRows_wirePolyBasis35 s i)

lemma pmap_wireBasis8 (s : Rank32.Shape) :
    PMap (wireBasis8 s) :=
  (pmap_wireBasis35 s).comp pmap_padGate27

lemma pmap_matVec33 : PMap (fun z : Mat33 × E32 => matVec33 z.1 z.2) := by
  refine pmap_real_pi fun r => ?_
  unfold matVec33
  refine IsPoly.sum Finset.univ fun c _ => ?_
  have hPrc : IsPoly (fun z : Mat33 × E32 => z.1 r c) :=
    (isPoly_mat_entry r c).comp PMap.fst
  have hxc : IsPoly (fun z : Mat33 × E32 => z.2 c) :=
    (isPoly_coord c).comp PMap.snd
  exact hPrc.mul hxc

private lemma semi_actual_of_shape (s : Rank32.Shape) :
    Semi (fun P : Mat33 =>
      P ∈ Gr8 ∧ ∃ v : Fin 27 → ℝ, ∀ i : Fin 8,
        matVec33 P (wireBasis8 s v i) = wireBasis8 s v i) := by
  refine semi_Gr8.and ?_
  have hrel : Semi (fun z : Mat33 × (Fin 27 → ℝ) =>
      ∀ i : Fin 8, matVec33 z.1 (wireBasis8 s z.2 i) = wireBasis8 s z.2 i) := by
    refine Semi.all_finite fun i => ?_
    have hw : PMap (fun z : Mat33 × (Fin 27 → ℝ) => wireBasis8 s z.2 i) :=
      ((PMap.proj i).comp (pmap_wireBasis8 s)).comp PMap.snd
    exact semi_eq (pmap_matVec33.comp (PMap.fst.prod hw)) hw
  exact hrel.exists_vector

theorem semi_ActualSpacesA : Semi (fun P : Mat33 => P ∈ ActualSpacesA) :=
  (semi_actual_of_shape .square16).congr fun P =>
    (mem_ActualSpaces_iff_wireBasis8 .square16 P).symm

theorem semi_ActualSpacesB : Semi (fun P : Mat33 => P ∈ ActualSpacesB) :=
  (semi_actual_of_shape .product20).congr fun P =>
    (mem_ActualSpaces_iff_wireBasis8 .product20 P).symm

theorem semi_ActualSpacesC : Semi (fun P : Mat33 => P ∈ ActualSpacesC) :=
  (semi_actual_of_shape .product24).congr fun P =>
    (mem_ActualSpaces_iff_wireBasis8 .product24 P).symm

theorem semi_OmegaA : Semi (fun P : Mat33 => P ∈ OmegaA) :=
  semi_closure semi_ActualSpacesA

theorem semi_OmegaB : Semi (fun P : Mat33 => P ∈ OmegaB) :=
  semi_closure semi_ActualSpacesB

theorem semi_OmegaC : Semi (fun P : Mat33 => P ∈ OmegaC) :=
  semi_closure semi_ActualSpacesC

theorem semi_OmegaUnion : Semi (fun P : Mat33 => P ∈ OmegaUnion) :=
  (semi_OmegaA.or semi_OmegaB).or semi_OmegaC

theorem semi_DropLocusA : Semi (fun P : Mat33 => P ∈ DropLocusA) :=
  semi_OmegaA.and semi_Gr8Pi31

theorem semi_DropLocusB : Semi (fun P : Mat33 => P ∈ DropLocusB) :=
  semi_OmegaB.and semi_Gr8Pi31

theorem semi_DropLocusC : Semi (fun P : Mat33 => P ∈ DropLocusC) :=
  semi_OmegaC.and semi_Gr8Pi31

theorem semi_DropLocusUnion : Semi (fun P : Mat33 => P ∈ DropLocusUnion) :=
  semi_OmegaUnion.and semi_Gr8Pi31

/-- Every limit space `P ∈ OmegaUnion` continues to contain the initial degree-2 prefix
`{1, X, X²}` (`DROP-FLAG` §1, `SharedReadout.grass_preserves_prefix`). -/
theorem mem_OmegaUnion_fixes_prefix2 {P : Mat33} (hP : P ∈ OmegaUnion) :
    ∀ k : Fin 33, k.val ≤ 2 → matVec33 P (ebasis k) = ebasis k := by
  intro k hk
  have hclosed : IsClosed {Q : Mat33 | matVec33 Q (ebasis k) = ebasis k} :=
    isClosed_eq (pmap_continuous (pmap_matVec33.comp (PMap.id.prod (PMap.const (ebasis k)))))
      continuous_const
  have hfix_shape : ∀ s : Rank32.Shape, ∀ v : Fin 27 → ℝ,
      ebasis k ∈ Submodule.span ℝ (Set.range (wireBasis8 s v)) := by
    intro s v
    have hk_cases : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 := by omega
    rcases hk_cases with h0 | h1 | h2
    · have heq : wireBasis8 s v 0 = ebasis k := by
        have hk0 : k = 0 := Fin.ext h0; subst hk0
        ext j
        have hlhs : wireBasis8 s v 0 j = (1 : ℝ[X]).coeff j.val := by
          cases s <;> rfl
        rw [hlhs, coeff_one]
        unfold ebasis
        exact if_congr ⟨fun h => Fin.ext (show j.val = (0 : Fin 33).val from h),
          fun h => by subst h; rfl⟩ rfl rfl
      rw [← heq]; exact Submodule.subset_span ⟨0, rfl⟩
    · have heq : wireBasis8 s v 1 = ebasis k := by
        have hk1 : k = 1 := Fin.ext h1; subst hk1
        ext j
        have hlhs : wireBasis8 s v 1 j = (X : ℝ[X]).coeff j.val := by
          cases s <;> rfl
        rw [hlhs, coeff_X]
        unfold ebasis
        exact if_congr ⟨fun h => Fin.ext (show j.val = (1 : Fin 33).val from h),
          fun h => by subst h; rfl⟩ rfl rfl
      rw [← heq]; exact Submodule.subset_span ⟨1, rfl⟩
    · have heq : wireBasis8 s v 2 = ebasis k := by
        have hk2 : k = ⟨2, by decide⟩ := Fin.ext h2; subst hk2
        ext j
        have hlhs : wireBasis8 s v 2 j = (X ^ 2 : ℝ[X]).coeff j.val := by
          have hX2 : (X * X : ℝ[X]) = X ^ 2 := (sq X).symm
          cases s <;> simpa [wireBasis8, wireBasis35, wirePolyBasis35, polyToE32] using
            congrArg (fun q : ℝ[X] => q.coeff j.val) hX2
        rw [hlhs, coeff_X_pow]
        unfold ebasis
        exact if_congr ⟨fun h => Fin.ext (show j.val = (⟨2, by decide⟩ : Fin 33).val from h),
          fun h => by subst h; rfl⟩ rfl rfl
      rw [← heq]; exact Submodule.subset_span ⟨2, rfl⟩
  have hsubA : ActualSpacesA ⊆ {Q : Mat33 | matVec33 Q (ebasis k) = ebasis k} := by
    intro Q hQ
    obtain ⟨hQg, v, hfv⟩ := (mem_ActualSpaces_iff_wireBasis8 .square16 Q).mp hQ
    have hsub := (eq_projOfFrame_gramSchmidt8_of_fixes hQg
      (linearIndependent_wireBasis8 .square16 v) hfv).1
    change matVec33 Q (ebasis k) = ebasis k
    rw [← mem_subspaceOfProj_iff, hsub]; exact hfix_shape .square16 v
  have hsubB : ActualSpacesB ⊆ {Q : Mat33 | matVec33 Q (ebasis k) = ebasis k} := by
    intro Q hQ
    obtain ⟨hQg, v, hfv⟩ := (mem_ActualSpaces_iff_wireBasis8 .product20 Q).mp hQ
    have hsub := (eq_projOfFrame_gramSchmidt8_of_fixes hQg
      (linearIndependent_wireBasis8 .product20 v) hfv).1
    change matVec33 Q (ebasis k) = ebasis k
    rw [← mem_subspaceOfProj_iff, hsub]; exact hfix_shape .product20 v
  have hsubC : ActualSpacesC ⊆ {Q : Mat33 | matVec33 Q (ebasis k) = ebasis k} := by
    intro Q hQ
    obtain ⟨hQg, v, hfv⟩ := (mem_ActualSpaces_iff_wireBasis8 .product24 Q).mp hQ
    have hsub := (eq_projOfFrame_gramSchmidt8_of_fixes hQg
      (linearIndependent_wireBasis8 .product24 v) hfv).1
    change matVec33 Q (ebasis k) = ebasis k
    rw [← mem_subspaceOfProj_iff, hsub]; exact hfix_shape .product24 v
  rcases hP with (hA | hB) | hC
  · exact closure_minimal hsubA hclosed hA
  · exact closure_minimal hsubB hclosed hB
  · exact closure_minimal hsubC hclosed hC

end
end MultiplicationBudget.DropUnion
