module
public import StructureCompetition.Angular.SexticLongOutputs
public import StructureCompetition.Angular.ProductComponents

/-! ANGULAR §6, genuine product components. The private binary word argument
uses a normalized vector in each direction, so its lower bound holds on
the unit sphere of each fixed real norm, not just on the whole space. -/
@[expose] public section
namespace StructureCompetition.Angular
open Real Set
noncomputable section

abbrev sexticProduct (η : ℝ) (s : ℕ) : (Fin s → ℂ) → Fin s → ℂ :=
  Pi.map (fun _ : Fin s => sextic η)
abbrev outSet {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    (f : E → F) (c : ConnectedComponents (stableCore f)) :=
  closure (f '' stableComponentSet f c)

structure BinaryOutputs {E : Type*} [TopologicalSpace E] (f : E → ℂ) where
  component : Bool → ConnectedComponents (stableCore f)
  covers : ∀ z : ℂ, ∃ b, z ∈ outSet f (component b)
  dominates : ∀ c, ∃ b, outSet f c ⊆ outSet f (component b)
  scales : ∀ b, Conical (outSet f (component b))
  privatePoint : Bool → ℂ
  unit : ∀ b, ‖privatePoint b‖ = 1
  separated : ∀ b, privatePoint b ∉ outSet f (component (!b))

def sexticError (η : ℝ) := Real.sqrt ((1+10*Real.sqrt 5/Real.sqrt (500+η^2))/2)

theorem sextic_binary_sharp {η : ℝ} (hp : 0 < η) :
    ∃ h : BinaryOutputs (sextic η),
      (∀ b, Metric.infDist (h.privatePoint b) (outSet _ (h.component (!b))) = sexticError η) ∧
      ∀ b z, ‖z‖=1 → Metric.infDist z (outSet _ (h.component b)) ≤ sexticError η := by
  obtain ⟨φ,h⟩ := six_exists hp
  obtain ⟨C,D,hC,hD⟩ := h.actual_long_outputs
  have H := EuclideanArcMetric.two_long_outputs (show 0 ≤ φ bend by
    linarith only [h.angle_bounds.1,pi_pos]) h.angle_bounds.2.le h.cosine
  let w := Real.sqrt ((1+10*Real.sqrt 5/Real.sqrt (500+η^2))/2)
  have hw : 0 < w := by dsimp [w]; positivity
  obtain ⟨x,hx,hxd⟩ := H.1.1
  obtain ⟨y,hy,hyd⟩ := H.2.1.1
  have hpx : x ∉ arcCone (φ bend) (2*π) := by
    intro hx'; exact hw.ne' (hxd.symm.trans (Metric.infDist_zero_of_mem hx'))
  have hpy : y ∉ arcCone 0 (2*π-φ bend) := by
    intro hy'; exact hw.ne' (hyd.symm.trans (Metric.infDist_zero_of_mem hy'))
  let data : BinaryOutputs (sextic η) := {
    component := fun b => if b then C else D
    privatePoint := fun b => if b then y else x
    unit := by
      intro b; cases b <;> first | exact hx | exact hy
    separated := by
      intro b; cases b
      · simpa [outSet,hC] using hpx
      · simpa [outSet,hD] using hpy
    covers := by
      intro z
      have hz : z ∈ arcCone (φ bend) (2*π) ∪ arcCone 0 (2*π-φ bend) := by
        rw [show arcCone (φ bend) (2*π) ∪ arcCone 0 (2*π-φ bend) = univ from H.2.2];trivial
      rcases hz with hz|hz
      · exact ⟨true, by simpa [outSet,hC] using hz⟩
      · exact ⟨false, by simpa [outSet,hD] using hz⟩
    dominates := by
      intro c
      rcases h.all_outputs_dominated c with hd|hc
      · exact ⟨false,by simpa [outSet,hD] using hd⟩
      · exact ⟨true,by simpa [outSet,hC] using hc⟩
    scales := by
      intro b r hr z hz
      cases b
      · change z ∈ outSet _ D at hz; change r • z ∈ outSet _ D
        rw [outSet,hD] at hz ⊢; exact cone_scale hz hr
      · change z ∈ outSet _ C at hz; change r • z ∈ outSet _ C
        rw [outSet,hC] at hz ⊢; exact cone_scale hz hr }
  refine ⟨data,?_,?_⟩
  · intro b; cases b
    · change Metric.infDist x (outSet _ C) = _
      rw [outSet,hC]; exact hxd
    · change Metric.infDist y (outSet _ D) = _
      rw [outSet,hD]; exact hyd
  · intro b z hz; cases b
    · change Metric.infDist z (outSet _ D) ≤ _
      rw [outSet,hD]; exact H.2.1.2 ⟨z,hz,rfl⟩
    · change Metric.infDist z (outSet _ C) ≤ _
      rw [outSet,hC]; exact H.1.2 ⟨z,hz,rfl⟩

theorem sextic_binary_outputs {η : ℝ} (hp : 0 < η) : Nonempty (BinaryOutputs (sextic η)) :=
  ⟨(sextic_binary_sharp hp).choose⟩

variable {E : Type*} [TopologicalSpace E] {f : E → ℂ}
abbrev factorProduct (f : E → ℂ) (s : ℕ) : (Fin s → E) → Fin s → ℂ :=
  Pi.map (fun _ : Fin s => f)

/-- The exact cover number on any ray-hitting test set. In particular it
applies to arbitrary norm unit spheres, or to the whole space. -/
theorem BinaryOutputs.cover_number (h : BinaryOutputs f) (s : ℕ) (K : Set (Fin s → ℂ))
    (meet : ∀ w : Fin s → Bool, ∃ t : ℝ, 0<t ∧ t • (fun i => h.privatePoint (w i)) ∈ K) :
    IsLeast {n : ℕ | ∃ S : Finset (ConnectedComponents (stableCore (factorProduct f s))),
      S.card = n ∧ ∀ z ∈ K, ∃ c ∈ S, z ∈ outSet (factorProduct f s) c} (2^s) := by
  classical
  obtain ⟨e,he⟩ := stable_component_product (fun _ : Fin s => f)
  let code (c : ConnectedComponents (stableCore (factorProduct f s))) (i : Fin s) :=
    (h.dominates ((e.symm c) i)).choose
  have lower (S : Finset (ConnectedComponents (stableCore (factorProduct f s))))
      (hc : ∀ z∈K, ∃ c∈S, z ∈ outSet (factorProduct f s) c) : 2^s ≤ S.card := by
    have hall : Finset.univ ⊆ S.image code := by
      intro w _
      obtain ⟨t,ht,hm⟩ := meet w
      obtain ⟨c,hc',hz⟩ := hc _ hm
      have hpre := (he (e.symm c)).2
      rw [e.apply_symm_apply] at hpre
      rw [outSet,hpre] at hz
      refine Finset.mem_image.mpr ⟨c,hc',?_⟩
      funext i
      have hi := (h.dominates ((e.symm c) i)).choose_spec (mem_univ_pi.mp hz i)
      have hscaled := h.scales (code c i) t⁻¹ (inv_pos.mpr ht).le _ hi
      change t⁻¹ • (t • h.privatePoint (w i)) ∈ _ at hscaled
      rw [inv_smul_smul₀ ht.ne'] at hscaled
      by_contra ne
      have opposite : code c i = !(w i) := by
        cases hb : code c i <;> cases hw : w i <;> simp_all
      exact h.separated (w i) (opposite ▸ hscaled)
    simpa using (Finset.card_le_card hall).trans (Finset.card_image_le)
  let lift (w : Fin s → Bool) := e (fun i => h.component (w i))
  let S := Finset.univ.image lift
  have cover : ∀ z∈K, ∃ c ∈ S, z ∈ outSet (factorProduct f s) c := by
    intro z _
    choose w hw using (fun i => h.covers (z i))
    refine ⟨lift w,Finset.mem_image.mpr ⟨w,Finset.mem_univ _,rfl⟩,?_⟩
    rw [outSet,show closure (factorProduct f s '' stableComponentSet (factorProduct f s) (lift w)) =
      univ.pi (fun i => outSet f (h.component (w i))) from (he _).2]
    exact mem_univ_pi.mpr hw
  refine ⟨⟨S,le_antisymm ?_ (lower S cover),cover⟩,?_⟩
  · simpa [S] using (Finset.card_image_le (s:=Finset.univ) (f:=lift))
  · rintro n ⟨T,rfl,ht⟩;exact lower T ht

theorem sextic_product_sphere_cover_number {η : ℝ} (hp : 0<η) {s : ℕ} (hs : 0<s)
    (N : RealNorm (Fin s → ℂ)) :
    IsLeast {n : ℕ | ∃ S : Finset (ConnectedComponents (stableCore (sexticProduct η s))),
      S.card = n ∧ ∀ z : Fin s → ℂ, N z = 1 → ∃ c∈S, z∈outSet (sexticProduct η s) c} (2^s) := by
  obtain ⟨h⟩ := sextic_binary_outputs hp
  apply h.cover_number s {z | N z = 1}
  intro w
  let z := fun i => h.privatePoint (w i)
  have hn := N.pos_of_ne_zero (x:=z) (by
    intro he
    have hv : h.privatePoint (w ⟨0,hs⟩) = 0 := congrFun he ⟨0,hs⟩
    have hnorm := h.unit (w ⟨0,hs⟩)
    rw [hv,norm_zero] at hnorm; exact zero_ne_one hnorm)
  exact ⟨(N z)⁻¹,inv_pos.mpr hn,show N ((N z)⁻¹ • z)=1 by
    rw [N.map_smul',abs_of_pos (inv_pos.mpr hn),inv_mul_cancel₀ hn.ne']⟩

#print axioms sextic_binary_outputs
#print axioms sextic_product_sphere_cover_number
end
end StructureCompetition.Angular
