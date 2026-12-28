module

public import StructureCompetition.Physical45.RadialJets

/-! Compactness with an auxiliary radius excludes unlisted and singular roots in one outer box. -/
@[expose] public section
namespace StructureCompetition.Physical45.Radial
open Set Filter Topology Transition45
noncomputable section

variable {x : Fin 10 → Normal} {w d : Cubic} {s : Fin 10 → ℝ → Normal}
  {η L : ℝ}

lemma outer (hc : Centre w x)
    (hs : ∀ i, Branch (system d) (nil w) 0 (x i) (s i)) (hp : 0 < η) (L : ℝ) :
    ∃ b > (0:ℝ), ∀ᶠ t in 𝓝 (0:ℝ), ∀ q ∈ box b η L,
      slice q = nil (w + t • d) → ∃ i, s i t = q := by
  let f := fun z : (ℝ × ℝ) × Normal => system d (z.1.1,z.2)
  have hf : Continuous f :=
    (system_smooth d).continuous.comp (continuous_fst.fst.prodMk continuous_snd)
  have near : ∀ᶠ u in 𝓝 ((0:ℝ),(0:ℝ)), ∀ q ∈ box 1 η L, f (u,q) = nil w →
      dist q.1 centralShape ≤ u.2 → ∃ i, s i u.1 = q := by
    refine compact_fiber (R := fun u q => dist q.1 centralShape ≤ u.2 → ∃ i, s i u.1 = q)
      (compact_box _ _ _) (fun _ _ => hf.continuousAt) ?_
    intro q hq eq
    by_cases he : q.1 = centralShape
    · have hq0 : slice q = nil w := by simpa only [f,system,zero_smul,sub_zero] using eq
      obtain ⟨i,rfl⟩ := hc.complete q he (hp.trans_le hq.2.1.1) hq0
      have ht : Tendsto (fun z : (ℝ × ℝ) × Normal => (z.1.1,z.2))
          (𝓝 ((0,0),x i)) (𝓝 (0,x i)) :=
        (continuous_fst.fst.prodMk continuous_snd).continuousAt
      exact (ht.eventually (hs i).unique).mono fun _ h eq' _ => ⟨i,h eq'⟩
    have op : IsOpen {z : (ℝ × ℝ) × Normal | z.1.2 < dist z.2.1 centralShape} :=
      isOpen_lt continuous_fst.snd (continuous_snd.fst.dist continuous_const)
    exact (op.eventually_mem (x := ((0,0),q)) (dist_pos.mpr he)).mono
      fun _ lt _ le => (not_lt_of_ge le lt).elim
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp near
  have pos : ∀ᶠ b in 𝓝[>] (0:ℝ), 0 < b := self_mem_nhdsWithin
  obtain ⟨b,hb,hbV,hl⟩ := (pos.and (((eventually_mem_set.mpr hV).and
    (eventually_lt_nhds (show (0:ℝ) < 1 by exact zero_lt_one))).filter_mono
      nhdsWithin_le_nhds)).exists
  refine ⟨b,hb,?_⟩
  filter_upwards [hU] with t ht q hq eq
  exact hUV (show (t,b) ∈ U ×ˢ V from ⟨ht,hbV⟩) q ((nesting hl _ _).2 hq)
    ((root_shift _ _ _ _).mpr eq) hq.1

end
end StructureCompetition.Physical45.Radial
