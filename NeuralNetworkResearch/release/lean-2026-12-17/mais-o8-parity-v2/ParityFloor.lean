import ParityEntry

/-! §5 support reduction.  Work with the essential lower energy of
the positive phase event itself. Every odd shift of a negative event
is positive, so absolute continuity forces the same floor on the
terminal energy, not just at initialization. -/
noncomputable section
namespace MAIS.CoinLine.Parity.Original
open Mixed MeasureTheory Real Set Filter
open scoped Topology ENNReal
variable {η δ b c : ℝ} {S : State} {U : Hidden}

def Sublevel (η b : ℝ) := {r : Row | unpack.symm r ∈ plus η ∧ energy r < b}

def Good (η : ℝ) := {b : ℝ | 0 < volume (Sublevel η b)}

theorem sublevel_m (η b : ℝ) : MeasurableSet (Sublevel η b) := by
  exact (((phase_m η 0).diff (phase_m η 1)).preimage unpack.symm.measurable).inter
    (measurableSet_lt energy_m measurable_const)

theorem good_low (η : ℝ) : BddBelow (Good η) := by
  refine ⟨0,fun b hb => ?_⟩
  by_contra! hn
  have hz : Sublevel η b = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro r h
    have hr : 0 ≤ energy r := by unfold energy;positivity
    exact (hn.trans_le hr).not_ge h.2.le
  exact (show 0 < volume (Sublevel η b) from hb).ne (by rw [hz,measure_empty])

theorem good_patch :
    ∀ᶠ η : ℝ in 𝓝 0, 0 < η → lowerCost η ∈ Good η := by
  filter_upwards [positive_patch] with η h
  intro he
  obtain ⟨A,_,hv,hs⟩ := (h he).2.2.2 1 one_pos
  exact hv.trans_le (measure_mono (show A ⊆ Sublevel η (lowerCost η) from
    fun z hz => ⟨(hs z hz).2.2.2.1,(hs z hz).2.2.1⟩))

theorem separate (hp : lowerCost η ∈ Good η) (he : 0 < η) (hd : 0 < δ) :
    ∃ b c : ℝ, b ∈ Good η ∧ b < c ∧ c < topCost η ∧ c-δ < sInf (Good η) := by
  have hg := csInf_le (good_low η) hp
  have ht := hg.trans_lt (cost_room he).2.1
  obtain ⟨c,hc,hc'⟩ := exists_between
    (lt_min ht (lt_add_of_pos_right (sInf (Good η)) hd))
  obtain ⟨b,hb,hb'⟩ := exists_lt_of_csInf_lt (show (Good η).Nonempty from ⟨_,hp⟩) hc
  exact ⟨b,c,hb,hb',(lt_min_iff.mp hc').1,sub_lt_iff_lt_add.mpr (lt_min_iff.mp hc').2⟩

theorem cheap_floor (hb : b < sInf (Good η)) :
    ∀ᵐ S : State ∂volume, S ∈ plus η → b ≤ energy (unpack S) := by
  have hn : volume (Sublevel η b) = 0 := by
    by_contra h
    exact hb.not_ge (csInf_le (good_low η) (show b ∈ Good η from pos_of_ne_zero h))
  have hx : ∀ᵐ r ∂volume, r ∉ Sublevel η b := by simpa [ae_iff] using hn
  filter_upwards [(volume_preserving_funUnique (Fin 1) Row).quasiMeasurePreserving.ae hx]
    with S h
  intro hs
  exact le_of_not_gt fun hc => h ⟨by rw [unpack.symm_apply_apply];exact hs,hc⟩

theorem odd_floor (hb : b < sInf (Good η)) :
    ∀ᵐ S : State ∂volume, S ∈ minus η → ∀ k, b ≤ energy (unpack (Z η (2*k+1) S)) := by
  have ha : ∀ᵐ S : State ∂volume, ∀ n, Z η n S ∈ plus η → b ≤ energy (unpack (Z η n S)) := by
    refine ae_all_iff.mpr fun n => ?_
    have hx := mixed_ac L eps η (m:=1) (Measure.AbsolutelyContinuous.refl volume) n
    exact ae_of_ae_map (μ:=volume) (zm η n).aemeasurable ((cheap_floor hb).filter_mono hx.ae_le)
  filter_upwards [ha] with S h
  exact fun hs k => h _ (shift_odd hs k)

theorem terminal_floor (hb : b < sInf (Good η)) :
    ∀ᵐ S : State ∂volume, S ∈ minus η → ∀ U, ToEnd η (fun n => Z η n S) U → b ≤ size U := by
  filter_upwards [odd_floor hb] with S h
  intro hs U hy
  have ht : Tendsto (fun n => energy (unpack (Z η n S))) atTop (𝓝 (size U)) := by
    have hc : Continuous size := by unfold size;fun_prop
    simp_rw [energy_row]
    simpa only [Function.comp_def,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero] using
      ((hc.tendsto _).comp hy.2.2.2.2).add (hy.2.2.2.1.pow 2)
  have htop : Tendsto (fun k : ℕ => 2*k+1) atTop atTop :=
    tendsto_atTop_mono (fun k => show k ≤ 2*k+1 by omega) tendsto_id
  exact ge_of_tendsto (ht.comp htop) (Eventually.of_forall (h hs))

end MAIS.CoinLine.Parity.Original
