module

public import StructureCompetition.SemiGeometry.ComposeOpen

/-! Open projection pieces in product coordinates and under linear equivalences. -/
@[expose] public section
namespace StructureCompetition.SemiGeometry
open RealProjection Set Filter Topology
open scoped Polynomial Classical
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

theorem open_step {S : Set (E × F × ℝ)}
    (hs : Semi (fun z => z ∈ S))
    (ih : ∀ A : Set (E × F), Semi (fun z => z ∈ A) → Covered OpenPiece A) :
    Covered OpenPiece S := by
  let undo := fun R : Set ((E × F) × ℝ) => {z : E × F × ℝ | ((z.1,z.2.1),z.2.2) ∈ R}
  have he : S = undo (reassociate S) := rfl
  rw [he]
  refine (strips (semi_reassociate hs)).map undo rfl (fun _ _ => rfl) ?_
  intro R hr
  have hh : undo R = intersectBase R (Prod.fst '' R) :=
    Set.ext fun z => ⟨fun hz => ⟨⟨((z.1,z.2.1),z.2.2),hz,rfl⟩,hz⟩,fun hz => hz.2⟩
  have h := (ih _ hr.1.project_fst).refine
    (Q := fun A => OpenPiece A ∧ A ⊆ Prod.fst '' R) (fun _ h' hp => .single ⟨hp,h'⟩)
  rw [hh]
  refine h.map (intersectBase R) ?_ ?_ (fun _ ha => .single (open_piece_trans hr ha.1 ha.2))
  · ext x; simp [intersectBase]
  intro A B
  ext x
  simp only [intersectBase,mem_ofPred_eq,mem_union,or_and_right]

def forward (e : G ≃ₗ[ℝ] F) (U : Set (E × G)) :=
  {z : E × F | (z.1,e.symm z.2) ∈ U}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem forward_open (e : G ≃ₗ[ℝ] F) {U : Set (E × G)} (hu : OpenPiece U) :
    OpenPiece (forward e U) := by
  refine ⟨semi_pull e.symm hu.1,?_⟩
  intro x t hx V hv
  have he : e ⁻¹' V ∈ 𝓝 (e.symm t) :=
    e.toLinearMap.continuous_of_finiteDimensional.continuousAt.preimage_mem_nhds
      (by change V ∈ 𝓝 (e (e.symm t)); rwa [e.apply_symm_apply])
  filter_upwards [hu.2 x _ hx _ he] with y hy
  intro b hb
  obtain ⟨a,ha,ha'⟩ := hy (e.symm b) hb
  refine ⟨e a,ha,?_⟩
  change (y,e.symm (e a)) ∈ U
  rwa [e.symm_apply_apply]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem open_transfer (e : G ≃ₗ[ℝ] F) {S : Set (E × F)}
    (h : Covered OpenPiece (pull e S)) : Covered OpenPiece S := by
  have he : S = forward e (pull e S) := by
    ext z
    change z ∈ S ↔ (z.1,e (e.symm z.2)) ∈ S
    rw [e.apply_symm_apply]
  rw [he]
  exact h.map (forward e) rfl (fun _ _ => rfl) (fun _ hx => .single (forward_open e hx))

lemma model_open (n : ℕ) (S : Set (E × Model n)) (h : Semi (fun z => z ∈ S)) :
    Covered OpenPiece S := by
  induction n with
  | zero =>
    refine .single ⟨h,?_⟩
    intro x t _ V hv
    exact Eventually.of_forall fun y b hb => ⟨b,by rw [Subsingleton.elim b t]; exact mem_of_mem_nhds hv,hb⟩
  | succ n ih =>
    exact open_transfer (joinCoord n) (open_step (semi_pull _ h) ih)

theorem open_cover {S : Set (E × F)} (h : Semi (fun z => z ∈ S)) : Covered OpenPiece S :=
  open_transfer (fromModel F) (model_open _ _ (semi_pull _ h))

end

end StructureCompetition.SemiGeometry
