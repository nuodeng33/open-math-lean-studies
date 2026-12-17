module

public import MAISO6Rank
@[expose] public section

/-! A finite spanning core with nonzero coverage of all input coordinates
uniformly separates its perpendicular space from rank-one axes. -/
namespace MAIS.O6
noncomputable section
open MeasureTheory Filter Topology Metric Set
open scoped ENNReal
variable {p : ℕ} {I : Type} [Fintype I]
abbrev Core (I : Type) (p : ℕ) := I → Feature p

def Covers (z : Core I p) := ∀ c, ∃ i, z i c ≠ 0
def Perp (z : Core I p) (e : Feature p) := ∀ i, pairing e (z i) = 0

omit [Fintype I] in
theorem good_of_perp {z : Core I p} {e : Feature p} (hz : Covers z)
    (hn : ‖e‖ = 1) (ho : Perp z e) : ∃ u v, planeGood e u v := by
  have he : e ≠ 0 := by intro he; simp [he] at hn
  obtain ⟨a,ha⟩ := Function.ne_iff.mp he
  obtain ⟨i,hi⟩ := hz a
  by_contra h
  have ha' : e a ≠ 0 := ha
  have ht : pairing e (z i) = e a * z i a := by
    unfold pairing
    apply Finset.sum_eq_single_of_mem a (Finset.mem_univ a)
    intro b _ hb
    have hb' : e b = 0 := by
      by_contra hn'
      exact h (off_axis ha' hn' hb.symm)
    simp [hb']
  exact mul_ne_zero ha' hi (ht.symm.trans (ho i))

def Viable (δ : ℝ) (e : Feature p) :=
  ∃ u v, Q e u ≠ 0 ∧ δ < √|(B e u v)^2-Q e u * Q e v| ∧
    δ * ‖u‖ < 1 ∧ δ * ‖v‖ < 1

def Separated (δ : ℝ) (z : Core I p) :=
  ∀ e : Feature p, ‖e‖ = 1 → Perp z e → Viable δ e

omit [Fintype I] in
theorem uniform_core {z : Core I p} (hz : Covers z) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ z' in 𝓝 z, Separated δ z' := by
  let P := fun t : ℝ × Core I p => fun e : Feature p => Perp t.2 e → Viable t.1 e
  have hw : ∀ᶠ t in 𝓝 ((0:ℝ), z), ∀ e ∈ sphere (0:Feature p) 1, P t e := by
    apply (isCompact_sphere _ _).eventually_forall_of_forall_eventually
    intro e he
    rw [mem_sphere,dist_zero_right] at he
    by_cases ho : Perp z e
    · obtain ⟨u,v,hu,hv⟩ := good_of_perp hz he ho
      let x₀ : ((ℝ × Core I p) × Feature p) := ((0,z),e)
      have h₁ : ∀ᶠ x : ((ℝ × Core I p) × Feature p) in 𝓝 x₀, Q x.2 u ≠ 0 :=
        (show Continuous (fun x : ((ℝ × Core I p) × Feature p) => Q x.2 u) by unfold Q B;fun_prop).continuousAt (x:=x₀) |>.eventually
          (isOpen_ne.mem_nhds (show Q e u ≠ (0:ℝ) from hu))
      have h₂ : ∀ᶠ x : ((ℝ × Core I p) × Feature p) in 𝓝 x₀, x.1.1 < √|(B x.2 u v)^2-Q x.2 u * Q x.2 v| := by
        refine (isOpen_lt (f:=fun x : ((ℝ × Core I p) × Feature p) => x.1.1)
          (g:=fun x : ((ℝ × Core I p) × Feature p) => √|(B x.2 u v)^2-Q x.2 u * Q x.2 v|)
          (by fun_prop) (by unfold Q B; fun_prop)).mem_nhds ?_
        exact Real.sqrt_pos.mpr (abs_pos.mpr hv)
      have h₃ (w : InputPair p) : ∀ᶠ x : ((ℝ × Core I p) × Feature p) in 𝓝 x₀, x.1.1 * ‖w‖ < 1 :=
        (show Continuous (fun x : ((ℝ × Core I p) × Feature p) => x.1.1 * ‖w‖) by fun_prop).continuousAt.eventually
          (gt_mem_nhds (by simp [x₀]))
      filter_upwards [h₁,h₂,h₃ u,h₃ v] with x hx hy hr hs
      exact fun _ => ⟨u,v,hx,hy,hr,hs⟩
    · unfold Perp at ho
      push_neg at ho
      obtain ⟨i,hi⟩ := ho
      have he' : ∀ᶠ x : (ℝ × Core I p) × Feature p in 𝓝 ((0,z),e),
          pairing x.2 (x.1.2 i) ≠ 0 :=
        (show Continuous (fun x : (ℝ × Core I p) × Feature p => pairing x.2 (x.1.2 i))
          by unfold pairing;fun_prop).continuousAt (x:=(((0:ℝ),z),e)) |>.eventually (isOpen_ne.mem_nhds (show pairing e (z i) ≠ (0:ℝ) from hi))
      filter_upwards [he'] with x hx
      exact fun h => (hx (h i)).elim
  rw [nhds_prod_eq] at hw
  have hs : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ᶠ z' in 𝓝 z, ∀ e ∈ sphere (0:Feature p) 1, P (δ,z') e :=
    hw.curry.filter_mono nhdsWithin_le_nhds
  obtain ⟨δ,he,hδ⟩ := (hs.and eventually_mem_nhdsWithin).exists
  refine ⟨δ,hδ,he.mono fun z' h e hn => ?_⟩
  exact h e (by rw [mem_sphere,dist_zero_right,hn])

#print axioms uniform_core
end
end MAIS.O6
