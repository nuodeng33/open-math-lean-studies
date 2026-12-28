module
public import StructureCompetition.SemiGeometry.Components

@[expose] public section

-- UniformComponents.lean
section
/-! A uniform (parameter-independent) finite decomposition with path connected
or empty fibers, rather than just finiteness for each individual parameter. -/
namespace MF25.ChapterSix.FiberCount
open StructureCompetition StructureCompetition.SemiGeometry StructureCompetition.RealProjection Set
noncomputable section
variable {E F X Y:Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
def RPiece (π:E→Y) (A:Set E) := Semi (fun x=>x∈A) ∧ ∀ y,
  (A∩π⁻¹' {y}).Nonempty → IsPathConnected (A∩π⁻¹' {y})
def Rel (π:E→Y) := ∀ S:Set E, Semi (fun x=>x∈S) → Covered (RPiece π) S
private theorem step {π:E→Y} (ih:Rel π) : Rel (fun t:E×ℝ=>π t.1) := by
  intro S hS
  refine (strips hS).refine ?_
  intro U _ hu
  have h := (scalar_sections hu.1).refine (Q:=fun A=>Selects U A ∧ RPiece π A)
    (fun B _ hB=>by
      obtain ⟨hb,g,hg,hg'⟩:=hB
      refine (ih _ hb).refine ?_
      intro A ha hA
      exact .single ⟨⟨hA.1,g,hg.mono ha,fun _ h=>hg' _ (ha h)⟩,hA⟩)
  have he:restrictBase U ∅=∅:=by ext; simp [restrictBase]
  have hh (A B:Set E):restrictBase U (A∪B)=restrictBase U A ∪ restrictBase U B:=by
    ext; simp [restrictBase,and_or_left]
  rw [←over_proj U]
  refine h.map (restrictBase U) he hh ?_
  rintro A ⟨⟨ha,g,hc,hg⟩,hA⟩
  refine .single ⟨restrict_semi hu.1 ha,?_⟩
  intro y hn
  have eq : restrictBase U A ∩ (fun t:E×ℝ=>π t.1)⁻¹' {y} =
      restrictBase U (A∩π⁻¹' {y}) := by ext z; exact and_assoc
  rw [eq] at hn ⊢
  obtain ⟨z,hz⟩:=hn
  exact path_over hu.2.2 (hA.2 y ⟨z.1,hz.2⟩)
    (hc.mono inter_subset_left) (fun x hx=>hg x hx.1)
omit [FiniteDimensional ℝ F] in
private theorem transfer (e:E ≃ₗ[ℝ] F) {π:F→Y} (ih:Rel (π∘e)) : Rel π := by
  intro S hS
  let A:= e ⁻¹' S
  have hh := ih A (hS.preimage (PMap.linear e.toLinearMap))
  rw [←image_preimage_eq S e.surjective]
  refine hh.map (fun U=>e '' U) (image_empty _) (image_union _) ?_
  rintro U ⟨hU,hC⟩
  refine .single ⟨(hU.preimage (PMap.linear e.symm.toLinearMap)).congr
      (fun _=>by simp [LinearEquiv.image_eq_preimage_symm]),?_⟩
  intro y hn
  have eq : e '' (U∩(π ∘ e) ⁻¹' {y})=e '' U∩π ⁻¹' {y} := by
    ext x; constructor
    · rintro ⟨z,⟨hz,hp⟩,rfl⟩;exact ⟨⟨z,hz,rfl⟩,hp⟩
    · rintro ⟨⟨z,hz,rfl⟩,hp⟩;exact ⟨z,⟨hz,hp⟩,rfl⟩
  rw [←eq] at hn ⊢
  exact (hC y (image_nonempty.mp hn)).image e.toLinearMap.continuous_of_finiteDimensional
private theorem model (n:ℕ) : Rel (Prod.fst:E×Model n→E) := by
  induction n with
  | zero =>
    intro S hs
    refine .single ⟨hs,?_⟩
    intro y hn
    obtain ⟨z,hz⟩:=hn
    suffices S ∩ (Prod.fst : E × Model 0 → E) ⁻¹' {y} = {z} by
      rw [this];exact isPathConnected_singleton _
    exact Set.eq_singleton_iff_unique_mem.mpr ⟨hz, fun w hw=>Prod.ext
      (show w.1=z.1 from (show w.1=y from hw.2).trans (show z.1=y from hz.2).symm) (Subsingleton.elim ..)⟩
  | succ n ih =>
    let e := (LinearEquiv.prodAssoc ℝ E (Model n) ℝ).trans
      ((LinearEquiv.refl ℝ E).prodCongr (joinCoord n))
    exact transfer e (step ih)
theorem uniform_path_piece_cover : Rel (Prod.fst:E×F→E) :=
  transfer ((LinearEquiv.refl ℝ E).prodCongr (fromModel F)) (model _)
/-- A single bound works simultaneously in every fiber, not just a finite
number depending on y. The witness is the number of pieces in a global cover. -/
theorem uniform_fiber_component_bound (S : Set (E×F)) (hs:Semi (fun z=>z∈S)) :
    ∃ N:ℕ, ∀ y:E, Finite (ConnectedComponents (Above S y)) ∧
      Nat.card (ConnectedComponents (Above S y)) ≤ N := by
  classical
  obtain ⟨C,hf,hu,hp⟩:= (uniform_path_piece_cover S hs).finite
  let _ := hf.fintype
  refine ⟨Nat.card C,?_⟩
  intro y
  let G:= ConnectedComponents (Above S y)
  let rep (g:G) : Above S y := Quotient.out g
  have repr (g:G) : ConnectedComponents.mk (rep g)=g := Quotient.out_eq _
  have existsU (g:G) : ∃ U:C, (y,(rep g).val)∈U.val := by
    have h : (y,(rep g).val)∈⋃₀ C:=hu ▸ (rep g).property
    obtain ⟨U,hU,hm⟩:=mem_sUnion.mp h
    exact ⟨⟨U,hU⟩,hm⟩
  choose get hget using existsU
  have inj : Function.Injective get := by
    intro g k eq
    let U:= (get g).val
    have hu' : U⊆S := hu ▸ subset_sUnion_of_mem (get g).property
    let A:=U ∩ (Prod.fst:E×F→E) ⁻¹' {y}
    have hg:(y,(rep g).val)∈A := ⟨hget g,rfl⟩
    have hk:(y,(rep k).val)∈A := ⟨by change (y,(rep k).val) ∈ (get g).val;rw [eq];exact hget k,rfl⟩
    have hap := ((hp _ (get g).property).2 y ⟨_,hg⟩).image continuous_snd
    have ha : Prod.snd '' A ⊆ Above S y := by
      rintro _ ⟨⟨x,z⟩,h,rfl⟩
      have e:x=y:=h.2
      exact e ▸ hu' h.1
    have j := (hap.joinedIn _ (mem_image_of_mem Prod.snd hg) _
      (mem_image_of_mem Prod.snd hk)).mono ha
    have jj : Joined (rep g) (rep k) := (joinedIn_iff_joined (rep g).property (rep k).property).mp j
    rw [←repr g,←repr k]
    exact ConnectedComponents.coe_eq_coe'.mpr
      (pathComponent_subset_component _ (mem_pathComponent_iff.mpr jj.symm))
  exact ⟨Finite.of_injective get inj,Nat.card_le_card_of_injective get inj⟩
#print axioms uniform_fiber_component_bound
#print axioms uniform_path_piece_cover
end
end MF25.ChapterSix.FiberCount
end
