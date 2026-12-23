module

public import StructureCompetition.Physical45.RadialRates

/-! One common positive inner radius realizes all eleven prefix lengths. -/
@[expose] public section
namespace StructureCompetition.Physical45.Radial
open Set Filter Topology Transition45
noncomputable section

variable {s : Fin 10 → ℝ → Normal} {v : Fin 10 → Shape}

def Cut (m : Fin 11) (a : ℝ) (x : Fin 10 → Normal) :=
  ∀ i : Fin 10, (i.val < m.val → dist (x i).1 centralShape < a) ∧
    (m.val ≤ i.val → a < dist (x i).1 centralShape)

lemma cuts_on_ray {P : ℝ → Prop}
    (hp : ∀ i, (s i 0).1 = centralShape)
    (hd : ∀ i, HasDerivAt (fun t => (s i t).1) (v i) 0)
    (hv : StrictMono fun i => ‖v i‖) (pos : ∀ i, 0 < ‖v i‖)
    (ok : ∀ᶠ t in 𝓝[>] (0:ℝ), P t) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ m : Fin 11, ∃ t > (0:ℝ),
      P t ∧ StrictMono (fun i => dist (s i t).1 centralShape) ∧ Cut m a (fun i => s i t) := by
  refine eventually_all.mpr fun m => ?_
  obtain ⟨d,hd',between⟩ := radial_cut hv pos m
  have along : Tendsto (fun a : ℝ => a / d) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [zero_div] using (tendsto_nhdsWithin_of_tendsto_nhds
        (show Tendsto (fun a : ℝ => a / d) (𝓝 0) (𝓝 (0 / d)) from
          tendsto_id.div_const d) : Tendsto _ (𝓝[>] (0:ℝ)) _)
    · exact (show ∀ᶠ a in 𝓝[>] (0:ℝ), 0 < a from self_mem_nhdsWithin).mono
        fun _ h => div_pos h hd'
  have cmp : ∀ᶠ t in 𝓝[>] (0:ℝ), Cut m (d*t) (fun i => s i t) := by
    unfold Cut
    refine eventually_all.mpr fun i => ?_
    have lim := radius_limit (hp i) (hd i)
    by_cases e : i.val < m.val
    · filter_upwards [lim.eventually (gt_mem_nhds ((between i).1 e)), self_mem_nhdsWithin]
        with t ht (ht' : 0 < t)
      exact ⟨fun _ => (div_lt_iff₀ ht').mp ht, fun le => (e.not_ge le).elim⟩
    filter_upwards [lim.eventually (lt_mem_nhds ((between i).2 (not_lt.mp e))), self_mem_nhdsWithin]
      with t ht (ht' : 0 < t)
    exact ⟨fun lt => (e lt).elim, fun _ => (lt_div_iff₀ ht').mp ht⟩
  filter_upwards [along.eventually ok,along.eventually (ordered_radii hp hd hv),
    along.eventually cmp,self_mem_nhdsWithin] with a h ordered hcut (ha : 0 < a)
  exact ⟨a/d,div_pos ha hd',h,ordered,by rwa [mul_div_cancel₀ _ hd'.ne'] at hcut⟩

end
end StructureCompetition.Physical45.Radial
