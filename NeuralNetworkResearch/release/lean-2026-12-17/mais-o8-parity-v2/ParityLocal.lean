import ParityBand

/-! Uniform physical cutoffs for the original §4 interval and §5 (8).
    Step chosen before radius. The sign phase is read in the original
    predictor event, not from a scalar surrogate. -/
noncomputable section
namespace MAIS.CoinLine.Parity
open Mixed Finset Real Filter
open scoped Topology
variable {η A d : ℝ} {Y : ℕ → State} {U : Hidden} {S : State}

def localized (d ε η : ℝ) (Y : ℕ → State) (U : Hidden) :=
  EveryFlip Y ∧ band Y U (limitQ η U-1) d ∧ ∀ n,
    distSq U (Y n) < ε ∧
    |a (Y (n+2))| ≤ (1-1/10^9)*|a (Y n)| ∧
    ‖u (Y n)-U‖ ≤ 6000000000000*(η*|a (Y n)|) ∧
    |ratio Y n-(limitQ η U-1)| ≤ 3*10^15*η^2 + ε ∧
    |ratio Y n-(limitQ η U-1)| ≤ d/10^20

theorem localization (hd : 0 < d) (hd' : d ≤ 1) :
    ∀ᶠ η : ℝ in 𝓝 (0:ℝ), 0 < η → ∀ A ε : ℝ, 0 < ε → ∃ δ > (0:ℝ),
      ∀ Y U, ToEnd η Y U → arc η U → energy (unpack (Y 0)) ≤ A →
        energy (unpack (Y 0))-size U < δ → localized d ε η Y U := by
  filter_upwards [thermal_tight, gt_mem_nhds ηA_pos,
    below (b:=d/10^10) (fun η => 3000000*η^2) (by fun_prop) (by simp;positivity),
    below (b:=d/(2*10^20)) (fun η => 3*10^15*η^2) (by fun_prop) (by simp;positivity)]
    with η ht hη he' he''
  intro he A ε hε
  let x := min ε (min (1/10^9) (d/(2*10^20)))
  have hx : 0 < x := lt_min hε (lt_min (by norm_num) (by positivity))
  obtain ⟨δ,hδ,hh⟩ := rare_local he hη.le (ht he) A hx
  refine ⟨δ,hδ,?_⟩
  intro Y U hy hw hi hz
  have hm := hh Y U hy hi hz
  have hx' : x ≤ ε := min_le_left .. 
  have hx'' : x ≤ 1/10^9 := (min_le_right _ _).trans (min_le_left ..)
  have hx''' : x ≤ d/(2*10^20) := (min_le_right _ _).trans (min_le_right ..)
  have hn := arc_control (Y:=Y) hη.le hw (fun n => (hm n).2.trans_le hx'')
  have hf := every_of_arc he hη.le hy hn
  have hb (i : ℕ) : |ratio Y i-(limitQ η U-1)| ≤ 3*10^15*η^2 + x := by
    apply (abs_sub_le _ (curvature η (Y i)-1) _).trans
    rw [sub_sub_sub_cancel_right]
    exact add_le_add (ratio_bill he hη.le hy hn i) (hm i).2.le
  have hp (i : ℕ) : |ratio Y i-(limitQ η U-1)| ≤ d/10^20 := (hb i).trans (by linarith)
  exact ⟨hf,band_of_ratios hd hd' he he' hy hf hw hp,fun n =>
    ⟨(hm n).1.trans_le hx',contracting he hη.le hy hn n,ambient_bill he hη.le hy hn n,
      (hb n).trans (by linarith),hp n⟩⟩

theorem local_sign (hv : VisibleEnd η S U) (hf : EveryFlip (fun n => Z η n S)) :
    (S ∈ plus η ↔ 0 < a S) ∧ (S ∈ minus η ↔ a S < 0) := by
  have hu := hv.1.2.2.2.2
  have ht : Tendsto (fun n => gate (u (Z η n S)) (probe L)) atTop (𝓝 (gate U (probe L))) :=
    (show Continuous (fun r => gate r (probe L)) by unfold gate;fun_prop).continuousAt.tendsto.comp hu
  have hp := ht.eventually (lt_mem_nhds hv.2.2.2.2.1)
  have he (n : ℕ) : 0 < a (Z η (2*n+0) S) ↔ 0 < a S := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [show 2*(n+1)+0=2*n+0+1+1 by omega,hf (2*n+0+1),hf (2*n+0),not_not,ih]
  have ho (n : ℕ) : 0 < a (Z η (2*n+1) S) ↔ ¬0 < a S :=
    (hf (2*n)).trans (not_congr (he n))
  have hitphase (j : ℕ) (P : Prop) (h : ∀ n, 0 < a (Z η (2*n+j) S) ↔ P) :
      S ∈ phase η j ↔ P := by
    constructor
    · intro hh
      obtain ⟨n,hn⟩ := hh.exists
      exact (h n).mp ((hit_iff _ _ _).mp hn).1
    · intro hh
      filter_upwards [(parity_time j).eventually hp] with k hk
      exact (hit_iff _ _ _).mpr ⟨(h k).mpr hh,hk⟩
  have hz : a S ≠ 0 := hv.1.2.1 0
  have hneg : ¬0 < a S ↔ a S < 0 := ⟨fun h => lt_of_le_of_ne (le_of_not_gt h) hz,
    fun h => h.not_gt⟩
  change (S ∈ phase η 0 ∧ S ∉ phase η 1 ↔ _) ∧ (S ∈ phase η 1 ∧ S ∉ phase η 0 ↔ _)
  rw [hitphase 0 _ he,hitphase 1 _ ho]
  tauto

end MAIS.CoinLine.Parity
