module

public import StructureCompetition.PencilSelection.RecoveryLimit

/-!
# Two ordinary approximants already force the entire common readout space

PAIR-OBSTRUCTION.md §4. Extract one convergent subsequence of
projectors. Both outputs and all six recovered prefix vectors pass
to the same limit; its rank is at most eight.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

open SharedReadout

variable {S : ℕ → Reg} {f : ℝ[X]} {p : ℕ → ℝ[X]}
variable {A : Operator Ambient} {φ : ℕ → ℕ}

theorem projector_limit_mem
    (ht : Tendsto ((fun n => (image (S n)).starProjection) ∘ φ) atTop (𝓝 A))
    (hφ : Tendsto φ atTop atTop)
    (hp : CoeffLimit p f) (hs : ∀ᶠ n in atTop, p n ∈ S n) :
    coefficients f ∈ A.range := by
  have hc : Continuous (fun z : Operator Ambient × Ambient => z.1 z.2) :=
    continuous_fst.clm_apply continuous_snd
  have hh := hc.continuousAt.tendsto.comp (ht.prodMk_nhds ((hp.comp hφ).pack))
  have he : A (coefficients f) = coefficients f := by
    apply tendsto_nhds_unique hh
    refine (hp.comp hφ).pack.congr' ?_
    filter_upwards [hφ.eventually hs] with n hn
    exact (Submodule.starProjection_eq_self_iff.mpr (Submodule.mem_map_of_mem hn)).symm
  exact ⟨coefficients f,he⟩

variable {P : Prefix} {F G : ℝ[X]} {q : ℕ → ℝ[X]}

theorem projector_limit_prefix (hs : StandardPair F G) (hf : F ∈ P.V*P.V) (hg : G ∈ P.V*P.V)
    (hp : CoeffLimit p F) (hq : CoeffLimit q G)
    (he : ∀ᶠ n in atTop, recoveredSpace (p n) (q n) ≤ S n ∧ p n ∈ S n ∧ q n ∈ S n)
    (ht : Tendsto ((fun n => (image (S n)).starProjection) ∘ φ) atTop (𝓝 A))
    (hφ : Tendsto φ atTop atTop) : image (P.plane F G) ≤ A.range := by
  have hx := projector_limit_mem ht hφ hp (he.mono fun _ hn => hn.2.1)
  have hy := projector_limit_mem ht hφ hq (he.mono fun _ hn => hn.2.2)
  obtain ⟨H,T,hv,h₁,h₂⟩ := recovered_basis_limits hs hf hg hp hq
  apply Submodule.map_le_iff_le_comap.mpr
  refine plane_le P ?_ hx hy
  rw [hv]
  refine pair_span_le ?_ ?_ ?_
  · intro f hf
    exact projector_limit_mem ht hφ (limit_const f)
      (he.mono fun _ hn => hn.1 (old_mem (old_mem hf)))
  · exact projector_limit_mem ht hφ h₁ (he.mono fun _ hn => hn.1 (old_mem (new_mem _ _)))
  exact projector_limit_mem ht hφ h₂ (he.mono fun _ hn => hn.1 (new_mem _ _))

theorem ordinary_forces_closure (hs : StandardPair F G) (hf : F ∈ P.V*P.V) (hg : G ∈ P.V*P.V)
    (hp : CoeffLimit p F) (hq : CoeffLimit q G)
    (he : ∀ᶠ n in atTop, StandardPair (p n) (q n) ∧ (p n).coeff 23 = 0 ∧
      OrdinaryPair (p n) (q n)) :
    image (P.plane F G) ∈ grass (programs 6) := by
  let pred := fun n => StandardPair (p n) (q n) ∧ (p n).coeff 23 = 0 ∧ OrdinaryPair (p n) (q n)
  have hx (n : ℕ) : ∃ W, pred n → Program initial 6 W ∧
      recoveredSpace (p n) (q n) ≤ W ∧ p n ∈ W ∧ q n ∈ W := by
    by_cases h : pred n
    · obtain ⟨W,hW⟩ := h.2.2.joint h.1 h.2.1
      exact ⟨W,fun _ => hW⟩
    exact ⟨⊥,fun hm => (h hm).elim⟩
  choose S hS using hx
  have hv := he.mono fun n hn => hS n hn
  have hc : ∀ᶠ n in atTop, (image (S n)).starProjection ∈ projectors (programs 6) := by
    filter_upwards [hv] with n hn
    exact subset_grass _ ((six_iff _).mpr ⟨_,hn.1,rfl⟩)
  obtain ⟨A,hA,φ,hφ,ht⟩ := (projectors_compact _).tendsto_subseq' hc.frequently
  have hi := projector_limit_prefix hs hf hg hp hq (hv.mono fun _ hn => hn.2)
    ht hφ.tendsto_atTop
  have ha := range_in_grass hA
  have hr := Submodule.eq_of_le_of_finrank_le hi
    ((six_closure_dimension ha).trans_eq (plane_dimension P hs.deg1 hs.deg2).symm)
  exact hr.symm ▸ ha

end
end StructureCompetition.PencilSelection
