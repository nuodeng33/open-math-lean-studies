module
public import StructureCompetition.Angular.SexticProductCover

/-! The original maximum-of-block-Euclidean-norm menu error for every
strictly insufficient product menu. The distance argument uses the actual
nearest-point sets, not the weaker impossibility of an exact cover. -/
@[expose] public section
namespace StructureCompetition.Angular
open Real Set
noncomputable section

theorem sextic_product_max_error {η : ℝ} (hp : 0<η) {s j : ℕ}
    (hs : 0<s) (hj : 1≤j) (short : j<2^s) :
    W_M (sexticProduct η s) (Metric.sphere (0: Fin s → ℂ) 1) j = sexticError η := by
  classical
  let H := sexticProduct η s
  let S := fun c => H '' stableComponentSet H c
  let K := Metric.sphere (0: Fin s → ℂ) 1
  let W := sexticError η
  have hw : 0≤W := Real.sqrt_nonneg _
  let : Nonempty (Fin s) := ⟨⟨0,hs⟩⟩
  have hk : IsCompact K := isCompact_sphere ..
  have hn : K.Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
  obtain ⟨h,hsharp,hbound⟩ := sextic_binary_sharp hp
  obtain ⟨e,he⟩ := stable_component_product (fun _ : Fin s => sextic η)
  let C := e (fun _ => h.component false)
  let : Nonempty (ConnectedComponents (stableCore H)) := ⟨C⟩
  let code (c : ConnectedComponents (stableCore H)) (i : Fin s) :=
    (h.dominates ((e.symm c) i)).choose
  have ne (c) : (outSet H c).Nonempty := ((stableComponentSet_nonempty H c).image _).closure
  have ne₁ (b) : (outSet (sextic η) (h.component b)).Nonempty :=
    ((stableComponentSet_nonempty _ _).image _).closure
  change StructureCompetition.W S K j = W
  apply le_antisymm
  · refine (W_le_menuErr S hk hn {C} (Finset.singleton_nonempty C) (by simpa using hj)).trans ?_
    apply (menuErr_le_iff S hn {C} (Finset.singleton_nonempty C) W hk).2
    intro z hz
    simp only [menuPointErr, Finset.inf'_singleton, strategyErr, closedAttainable,S]
    have hnz : ‖z‖=1 := by simpa [K] using hz
    let A := outSet (sextic η) (h.component false)
    have ha := h.scales false
    have hcl : IsClosed A := isClosed_closure
    have hb (x : ℂ) (hr : ‖x‖≤1) : Metric.infDist x A ≤ W := by
      by_cases heq : x=0
      · rw [heq,Metric.infDist_zero_of_mem (ha.zero (ne₁ _))]; exact hw
      have hn₁ := norm_pos_iff.mpr heq
      let u := ‖x‖⁻¹ • x
      have hu : ‖u‖=1 := by
        change ‖(‖x‖⁻¹ : ℝ) • x‖ = 1; rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,inv_mul_cancel₀ hn₁.ne']
      have huv := hbound false u hu
      have heq' : ‖x‖ • u = x := smul_inv_smul₀ hn₁.ne' x
      calc
        Metric.infDist x A = Metric.infDist (‖x‖ • u) A := by rw [heq']
        _ = ‖x‖ * Metric.infDist u A := ha.distance hcl (ne₁ _) hn₁.le u
        _ ≤ ‖x‖ * W := mul_le_mul_of_nonneg_left huv hn₁.le
        _ ≤ W := mul_le_of_le_one_left hw hr
    choose y hy hyd using fun i : Fin s => hcl.exists_infDist_eq_dist (ne₁ false) (z i)
    have hy' : y∈outSet H C := by
      rw [outSet,show closure (H '' stableComponentSet H C)=univ.pi (fun _ : Fin s => A) from (he _).2]
      exact mem_univ_pi.mpr hy
    refine (Metric.infDist_le_dist_of_mem hy').trans ((dist_pi_le_iff hw).2 fun i => ?_)
    rw [←hyd i]
    exact hb _ ((norm_le_pi_norm z i).trans hnz.le)
  · apply le_csInf (W_set_nonempty S K hj)
    rintro _ ⟨T,ht,hcard,rfl⟩
    have miss : ∃ w : Fin s → Bool, w ∉ T.image code := by
      by_contra! hmem
      have hc := Finset.card_le_card (show Finset.univ ⊆ T.image code from fun w _ => hmem w)
      have hc' : 2^s ≤ T.card := by simpa using hc.trans Finset.card_image_le
      omega
    obtain ⟨w,hw'⟩ := miss
    let z := fun i => h.privatePoint (w i)
    have hz : z∈K := by
      change z∈Metric.sphere _ _
      rw [Metric.mem_sphere,dist_zero_right]
      apply le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => (h.unit (w i)).le)
      exact (h.unit (w ⟨0,hs⟩)).ge.trans (norm_le_pi_norm z ⟨0,hs⟩)
    refine le_trans ?_ (menuPointErr_le_menuErr S hk T ht hz)
    apply Finset.le_inf' ht
    intro c hc
    have hncode : code c ≠ w := fun eq => hw' (Finset.mem_image.mpr ⟨c,hc,eq⟩)
    obtain ⟨i,hi⟩ : ∃ i, code c i ≠ w i := by contrapose! hncode;exact funext hncode
    have opposite : code c i = !(w i) := by
      cases hb : code c i <;> cases hv : w i <;> simp_all
    apply (Metric.le_infDist (ne c)).2
    intro y hy
    have hprod := (he (e.symm c)).2
    rw [e.apply_symm_apply] at hprod
    change y ∈ outSet H c at hy
    rw [outSet,hprod] at hy
    have hiy : y i ∈ outSet (sextic η) (h.component (code c i)) :=
      (h.dominates ((e.symm c) i)).choose_spec (mem_univ_pi.mp hy i)
    rw [opposite] at hiy
    exact (hsharp (w i)).ge.trans ((Metric.infDist_le_dist_of_mem hiy).trans (dist_le_pi_dist z y i))

/-- Coupling the blocks through an arbitrary continuous surjective
reparameterization cannot reduce the number of closed stable outputs
needed on any fixed real norm sphere. No reverse bound for q is asserted. -/
theorem sextic_coupled_cover_lower {η : ℝ} (hp : 0<η) {s : ℕ} (hs : 0<s)
    (N : RealNorm (Fin s → ℂ)) {Q : Type*} [TopologicalSpace Q]
    (q : Q → Fin s → ℂ) (hc : Continuous q) (hq : Function.Surjective q)
    (T : Finset (ConnectedComponents (stableCore (sexticProduct η s ∘ q))))
    (cover : ∀ z : Fin s → ℂ, N z=1 → ∃ c∈T, z∈outSet (sexticProduct η s ∘ q) c) :
    2^s ≤ T.card := by
  classical
  let H := sexticProduct η s
  let step (c : ConnectedComponents (stableCore (H ∘ q))) :=
    (stableComponent_maps_into H hc hq c).exists.choose
  have sub (c) : outSet (H ∘ q) c ⊆ outSet H (step c) := by
    apply closure_mono
    rintro _ ⟨x,hx,rfl⟩
    exact mem_image_of_mem H ((stableComponent_maps_into H hc hq c).exists.choose_spec (mem_image_of_mem q hx))
  have sends : ∀ z : Fin s → ℂ, N z=1 → ∃ c∈T.image step, z∈outSet H c := by
    intro z hz;obtain ⟨c,ht,hy⟩ := cover z hz
    exact ⟨step c,Finset.mem_image.mpr ⟨c,ht,rfl⟩,sub c hy⟩
  exact ((sextic_product_sphere_cover_number hp hs N).2
    ⟨T.image step,rfl,sends⟩).trans Finset.card_image_le

theorem sextic_product_space_cover_number {η : ℝ} (hp : 0<η) (s : ℕ) :
    IsLeast {n : ℕ | ∃ S : Finset (ConnectedComponents (stableCore (sexticProduct η s))),
      S.card=n ∧ ∀ z : Fin s → ℂ, ∃ c∈S, z∈outSet (sexticProduct η s) c} (2^s) := by
  obtain ⟨h⟩ := sextic_binary_outputs hp
  simpa using h.cover_number s univ (fun _ => ⟨1,zero_lt_one,mem_univ _⟩)

#print axioms sextic_coupled_cover_lower
#print axioms sextic_product_space_cover_number
#print axioms sextic_product_max_error
end
end StructureCompetition.Angular
