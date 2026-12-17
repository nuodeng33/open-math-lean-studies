module

public import MAISO2FastCollect
public import MAISO2PatchPlan
public import MAISO2LowLower

@[expose] public section

/-! Theorem 3: below the transition. One finite batch of coarse
tests selects a suitable patch, uniformly over arbitrary (even
discontinuous) compatible policies. Its budget absorbs the constant-
cost shoulder stage. All tasks actually submitted are rational. -/
open Set MeasureTheory Filter
open scoped BigOperators Classical Topology
namespace MAIS.O2.Scalar
noncomputable section
open MAIS.O2.Radius MAIS.O2.Sparse

variable {x y t a c δ B : ℝ}


theorem phase_small_upper (hb : 0 < B) (hu : B < 1) (hd : 0 < δ) (hl : δ < cut B) :
    ∃ g C : ℝ, 0 < g ∧ 0 < C ∧ ∀ γ ∈ Ioc (0:ℝ) g, ∀ ζ ∈ Ico (0:ℝ) (1/2), ∃ n : ℕ,
      (n:ℝ)*(1-2*ζ)^2 ≤ C*Real.log (1/γ) ∧
      R (experiment (interval B) guess δ) ζ n ≤ F (interval B) guess δ+γ := by
  obtain ⟨r,a,hr,ha,hδ,hB,hD,hw⟩ := shoulder_params hb hu hd hl
  obtain ⟨s,d,hs,hc⟩ := coarse_tests hb hu hd hl hr hB hw
  obtain ⟨C,hC,hf⟩ := finite_fast (K:=ScalarRows) s d hs
  obtain ⟨D,hD',hc'⟩ := cap_of_bulk (arc_estimator hd hδ)
  refine ⟨min (Real.exp (-1)) (1/2),D+2*C,by positivity,by positivity,?_⟩
  intro γ hγ ζ hz
  have he := hγ.1
  obtain ⟨he',he''⟩ := le_min_iff.mp hγ.2
  obtain ⟨v,hv,hv',F',hF⟩ := hc' _ (show 1-2*ζ ∈ Ioc (0:ℝ) 1 from
    ⟨by linarith [hz.2],by linarith [hz.1]⟩)
  obtain ⟨n,hn,hplan⟩ := hf ζ hz (γ/2) (half_pos he) (by linarith) (by linarith)
  refine ⟨v.size+n,?_,?_⟩
  · have hlog : 1 ≤ Real.log (1/γ) := by
      rw [one_div,Real.log_inv]
      linarith [Real.log_le_log he he',Real.log_exp (-1)]
    rw [Nat.cast_add]
    rw [Batch.eff,hv] at hv'
    linarith only [hv',hn,mul_le_mul_of_nonneg_left (split_log he he'') hC.le,
      mul_le_mul_of_nonneg_left hlog hD'.le]
  rw [floor_eq hb hu.le hd.le,hw,show 2*r/4 + γ = (r+γ)/2 + γ/2 by ring]
  apply csInf_le (ceil_bdd (possible (interval_active hb.le) guess hd.le) hz _)
  apply hplan v.size ((r+γ)/2) (by positivity)
    (fun π i y => (π,y) ∈ experiment (interval B) guess δ i)
  intro z
  obtain ⟨j,hj⟩ := hc z
  obtain ⟨g,hg,hg'⟩ := patch_plan hu hd hr ha hB hD hF hv hz he j
  exact ⟨g,hg,fun π i y h => hg' π i y ⟨h.1,hj π h.2⟩⟩

theorem phase_small (hb : 0 < B) (hu : B < 1) (hd : 0 < δ) (hl : δ < cut B) :
    let f := F (interval B) guess δ
    (∀ ζ ∈ Ico (0:ℝ) (1/2), sampleCount B f δ ζ = ⊤ ∧
      ∀ n : ℕ, f < R (experiment (interval B) guess δ) ζ n) ∧
    ∃ g c C : ℝ, 0 < g ∧ 0 < c ∧ 0 < C ∧ ∀ γ ∈ Ioc (0:ℝ) g, ∀ ζ ∈ Ico (0:ℝ) (1/2),
      ∃ n : ℕ, IsLeast {m : ℕ | R (experiment (interval B) guess δ) ζ m ≤ f+γ} n ∧
        c*Real.log (1/γ)/(1-2*ζ)^2 ≤ (n:ℝ) ∧ (n:ℝ) ≤ C*Real.log (1/γ)/(1-2*ζ)^2 := by
  obtain ⟨hf,u,c,hu',hc,h1⟩ := phase_small_lower hb hu hd hl
  obtain ⟨v,C,hv,hC,h2⟩ := phase_small_upper hb hu hd hl
  refine ⟨hf,min u v,c,C,by positivity,hc,hC,?_⟩
  intro γ hγ ζ hz
  obtain ⟨h3,h4⟩ := le_min_iff.mp hγ.2
  obtain ⟨m,hm,hF⟩ := h2 γ ⟨hγ.1,h4⟩ ζ hz
  have he : ∃ n : ℕ, R (experiment (interval B) guess δ) ζ n ≤ F (interval B) guess δ+γ := ⟨m,hF⟩
  exact ⟨Nat.find he,⟨Nat.find_spec he,fun _ h => Nat.find_min' he h⟩,
    h1 γ h3 ζ hz _ (Nat.find_spec he), (Nat.cast_le.mpr (Nat.find_min' he hF)).trans
      ((le_div_iff₀ (sq_pos_of_pos (by linarith [hz.2] : 0 < 1-2*ζ))).mpr hm)⟩

#print axioms phase_small_upper
#print axioms phase_small

end
end MAIS.O2.Scalar
