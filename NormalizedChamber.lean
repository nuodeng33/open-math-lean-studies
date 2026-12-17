module

public import StiffTransport

@[expose] public section

open Matrix Filter Set Topology

namespace IE28
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem continuousAt_physicalK (c : ι → ℝ) (hc : Function.Injective c)
    (hn : ∀ i, c i ≠ 0) : ContinuousAt physicalK c := by
  apply continuousAt_pi.mpr
  intro i
  apply continuousAt_pi.mpr
  intro j
  have hinv (k : ι) (hk : k ≠ i) :
      ContinuousAt (fun x : ι → ℝ => (x i - x k)⁻¹) c :=
    ((continuous_apply i).continuousAt.sub (continuous_apply k).continuousAt).inv₀
      (sub_ne_zero.mpr (fun h => hk ((hc h).symm)))
  by_cases hij : i = j
  · subst j
    simp only [physicalK, Matrix.add_apply, ordinaryL, if_true, Matrix.diagonal_apply_eq]
    apply ContinuousAt.add
    · exact tendsto_finsetSum _ (fun k hk => (hinv k (Finset.mem_erase.mp hk).1).tendsto)
    · exact (continuous_apply i).continuousAt.inv₀ (hn i)
  · simp only [physicalK, Matrix.add_apply, ordinaryL, if_neg hij,
      Matrix.diagonal_apply_ne _ hij, add_zero]
    exact hinv j (Ne.symm hij)

/-- Finite ordered positive nodes with the largest node fixed at one.
The topology is genuinely the relative topology on this chamber. -/
abbrev NormalizedChamber (n : ℕ) :=
  { c : Fin (n+1) → ℝ // StrictMono c ∧ (∀ i, 0 < c i) ∧ c (Fin.last n) = 1 }

theorem normalized_chamber_stiff_gap {n : ℕ} (c₀ : NormalizedChamber n)
    (hminors : ∀ s : Set (Fin (n+1)), s.Nonempty → principalMinor (physicalK c₀.val) s ≠ 0)
    (hno : ∀ d : Fin (n+1) → ℝ, (∀ i, 0 < d i) →
      ¬ RepeatedOne (diagonal d * physicalK c₀.val)) :
    ∃ O : Set (NormalizedChamber n), IsOpen O ∧ c₀ ∈ O ∧
      ∃ ε > 0, ∀ c ∈ O, ∀ d : Fin (n+1) → ℝ, (∀ i, 0 < d i) →
        ε ≤ rootRadius ((1 : Matrix _ _ ℂ) - cm ((diagonal d)⁻¹ * collocationQ c.val)) := by
  obtain ⟨ε,he,hgap⟩ := local_uniform_stiff_radius (physicalK c₀.val) hminors hno
  have hK : ContinuousAt (fun c : NormalizedChamber n => physicalK c.val) c₀ :=
    (continuousAt_physicalK c₀.val c₀.property.1.injective
      (fun i => (c₀.property.2.1 i).ne')).comp continuous_subtype_val.continuousAt
  let S := {c : NormalizedChamber n | ∀ i j, |physicalK c.val i j - physicalK c₀.val i j| < ε}
  have hS : S ∈ 𝓝 c₀ := by
    show ∀ᶠ x : NormalizedChamber n in 𝓝 c₀, ∀ i j, |physicalK x.val i j - physicalK c₀.val i j| < ε
    apply Filter.eventually_all.mpr
    intro i
    apply Filter.eventually_all.mpr
    intro j
    have hi := (continuous_apply j).continuousAt.comp
      ((continuous_apply i).continuousAt.comp hK)
    have hz : ContinuousAt (fun c : NormalizedChamber n =>
        |physicalK c.val i j - physicalK c₀.val i j|) c₀ :=
      (hi.sub continuousAt_const).abs
    exact hz.tendsto.eventually (gt_mem_nhds (by simpa only [sub_self, abs_zero] using he))
  obtain ⟨O,hOS,hO,hc⟩ := mem_nhds_iff.mp hS
  refine ⟨O,hO,hc,ε,he,?_⟩
  intro c hOc d hd
  rw [physical_stiff_radius c.val c.property.1.injective
    (fun i => (c.property.2.1 i).ne') d (fun i => (hd i).ne')]
  exact hgap (physicalK c.val) (hOS hOc) d hd

#print axioms IE28.continuousAt_physicalK
#print axioms IE28.normalized_chamber_stiff_gap

end
end IE28
