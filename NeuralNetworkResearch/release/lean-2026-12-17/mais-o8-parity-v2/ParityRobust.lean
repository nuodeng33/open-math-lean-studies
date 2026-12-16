import ParityRealTrap

/-! A *single* perturbation radius works on both polygons for all cuts.
    Compactness is taken after closing each of the two mask choices on
    its cut. -/
noncomputable section
namespace MAIS.CoinLine.Parity.Plane
open Length827Trap Filter
open scoped Topology

abbrev CutKey := Bool × Fin 69
def headMask (j : ℕ) : Length827Bridge.Mask := fun c _ => decide (c ≤ 12*j)
def domain (k : CutKey) : Set W := polygon k.1 ∩ {w | compatible (headMask k.2.val) w}
def stages (j : ℕ) (w : W) :=
    (advance (offset j) w,advance back (advance (offset j) w))

theorem head_iff (i j : ℕ) : Length827Bridge.onTie (headMask j) i = true ↔ i ≤ j := by
  simp only [Length827Bridge.onTie,headMask,decide_eq_true_eq];omega

theorem clipped_compact (k : CutKey) : IsCompact (domain k) := by
  apply (bounded k.1).inter_right
  let m := headMask k.2.val
  have hc (i : ℕ) : Continuous (lin (cut i)) := by unfold lin;fun_prop
  have he : {w | compatible m w} =
      ⋂ i : ℕ, ⋂ (_ : 1 ≤ i), ⋂ (_ : i ≤ 68),
      ({w : W | Length827Bridge.onTie m i = true → 0 ≤ lin (cut i) w} ∩
       {w : W | Length827Bridge.onTie m i = false → lin (cut i) w ≤ 0}) := by
    ext w; simp only [Set.mem_iInter,Set.mem_inter_iff,Set.mem_setOf_eq,compatible]
  rw [he]
  refine isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_iInter fun _ => ?_
  cases e : Length827Bridge.onTie m i with
  | true =>
    simp only [forall_true_left,Bool.true_eq_false,IsEmpty.forall_iff,
      Set.setOf_true,Set.inter_univ]
    exact isClosed_le continuous_const (hc i)
  | false =>
    simp only [forall_true_left,Bool.false_eq_true,IsEmpty.forall_iff,
      Set.setOf_true,Set.univ_inter]
    exact isClosed_le (hc i) continuous_const

theorem adv_cont (d : ℤ × ℤ) : Continuous (advance d) := by unfold advance;fun_prop

theorem stage_control (k : CutKey) :
    ∀ᶠ δ : ℝ in 𝓝 (0:ℝ), ∀ w ∈ domain k, ∀ v z : W,
      dist v (stages k.2.val w).1 < δ → dist z (stages k.2.val w).2 < δ →
      positive v ∧ z ∈ core (!k.1) := by
  have hcity : IsCompact (stages k.2.val '' domain k) :=
    (clipped_compact k).image ((adv_cont _).prodMk ((adv_cont _).comp (adv_cont _)))
  have hop : IsOpen ({v : W | positive v} ×ˢ core (!k.1)) := by
    have h1 : IsOpen {v : W | positive v} :=
      (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_const continuous_snd)
    exact h1.prod (core_open _)
  have hsub : stages k.2.val '' domain k ⊆ {v : W | positive v} ×ˢ core (!k.1) := by
    rintro _ ⟨w,⟨hw,hm⟩,rfl⟩
    have ht := real_trap hw hm
    have hf : Length827Bridge.forward (headMask k.2.val) = offset k.2.val :=
      Length827Bridge.shift_eq (by omega) (fun i _ _ => head_iff i _)
    rw [hf] at ht
    exact ⟨ht.1,ht.2.2.1⟩
  obtain ⟨r,hr,hh⟩ := hcity.exists_thickening_subset_open hop hsub
  filter_upwards [gt_mem_nhds hr] with δ hd
  intro w hw v z hv hz
  have hdist : dist (v,z) (stages k.2.val w) < r := by
    rw [Prod.dist_eq]
    exact (max_lt hv hz).trans hd
  exact hh (Metric.mem_thickening_iff.mpr ⟨_,⟨w,hw,rfl⟩,hdist⟩)

theorem robust :
    ∃ δ > (0:ℝ), ∀ (b : Bool) (w : W) (m : Length827Bridge.Mask),
       w ∈ polygon b → compatible m w → ∀ v z : W,
       dist v (advance (Length827Bridge.forward m) w) < δ →
       dist z (advance back (advance (Length827Bridge.forward m) w)) < δ →
       positive v ∧ z ∈ core (!b) := by
  have h : ∀ᶠ δ : ℝ in 𝓝 (0:ℝ), ∀ k : CutKey, ∀ w ∈ domain k, ∀ v z : W,
      dist v (stages k.2.val w).1 < δ → dist z (stages k.2.val w).2 < δ →
      positive v ∧ z ∈ core (!k.1) := eventually_all.mpr stage_control
  have hpos : ∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ), 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ,hδ,hh⟩ := (hpos.and (h.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨δ,hδ,?_⟩
  intro b w m hw hm v z
  obtain ⟨j,⟨hj,hj'⟩,hc,hf⟩ := prefix_cell hw hm
  have bounds : 1 ≤ first b ∧ last b < 68 := by cases b <;> decide
  have h1 : 0 ≤ lin (cut j) w := hc _ (List.mem_append_right _ (by simp))
  have h2 : lin (cut (j+1)) w ≤ 0 := by
    have ht := hc (opposite (cut (j+1))) (List.mem_append_right _ (by simp))
    rw [relation] at ht
    exact neg_nonneg.mp ht
  have hg : compatible (headMask j) w := by
    intro i hi hi'
    constructor
    · intro hi0
      rcases lt_or_eq_of_le ((head_iff i j).mp hi0) with hl|rfl
      · exact h1.trans (cut_order hw hl).le
      · exact h1
    · intro hi0
      have hle : j+1 ≤ i := lt_of_not_ge (fun ht => Bool.false_ne_true
        (hi0.symm.trans ((head_iff i j).mpr ht)))
      rcases lt_or_eq_of_le hle with hl|rfl
      · exact (cut_order hw hl).le.trans h2
      · exact h2
  rw [hf]
  exact hh (b,⟨j,by omega⟩) w ⟨hw,hg⟩ v z

end MAIS.CoinLine.Parity.Plane
