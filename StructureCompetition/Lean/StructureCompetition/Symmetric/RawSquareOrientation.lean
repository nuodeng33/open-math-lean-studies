module

public import StructureCompetition.Symmetric.RawSquareComponents
public import StructureCompetition.Symmetric.RawThinErrors

@[expose] public section
open scoped Matrix Matrix.Norms.Elementwise Topology
open Filter Matrix
namespace StructureCompetition.RankOneAtom
open HermMat
variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}

/-- The sign of the frame determinant, only used on the real robust locus. -/
noncomputable def rawOrientation (P : Raw ℝ n n) : Bool := decide (0 < (frame P).det)

/-- Each real orientation retains all admissible choices of weights. -/
def rawOrientationFiber (n : ℕ) (b : Bool) : Set (Raw ℝ n n) :=
  {P | P ∈ robustLocus rawMap ∧ rawOrientation P = b}

lemma rawOrientation_reverse (i : Fin n) {P : Raw ℝ n n} (hp : P ∈ robustLocus rawMap) :
    rawOrientation (rawReverse i P) = !(rawOrientation P) := by
  have hne := (raw_square_det_iff P).mp (raw_robust_independent le_rfl hp)
  rw [rawOrientation,rawOrientation,rawReverse_det]
  rcases lt_or_gt_of_ne hne with h|h
  · simp [h,not_lt.mpr h.le]
  · simp [h,not_lt.mpr h.le]

lemma rawOrientation_constant {S : Set (Raw ℝ n n)}
    (hc : IsPreconnected S) (hs : S ⊆ robustLocus rawMap)
    {P Q : Raw ℝ n n} (hp : P ∈ S) (hq : Q ∈ S) :
    rawOrientation P = rawOrientation Q := by
  have hpos : ∀ X ∈ S, ∀ Y ∈ S, 0 < (frame X).det → 0 < (frame Y).det := by
    intro X hx Y hy hX
    by_contra! hY
    obtain ⟨Z,hz,he⟩ := hc.intermediate_value hy hx
      raw_square_frame_continuous.matrix_det.continuousOn
        (show (0 : ℝ) ∈ Set.Icc (frame Y).det (frame X).det from ⟨hY,hX.le⟩)
    exact (raw_square_det_iff Z).mp (raw_robust_independent le_rfl (hs hz)) he
  simp [rawOrientation, show (0 < (frame P).det) ↔ 0 < (frame Q).det from
    ⟨hpos P hp Q hq, hpos Q hq P hp⟩]

/-- The determinant sign is the only obstruction to path connectivity in
the square real robust locus. -/
theorem raw_square_join_real_iff (hn : 1 ≤ n) {P Q : Raw ℝ n n}
    (hp : P ∈ robustLocus rawMap) (hq : Q ∈ robustLocus rawMap) :
    JoinedIn (robustLocus rawMap) P Q ↔ rawOrientation P = rawOrientation Q := by
  have hconst {R : Raw ℝ n n} (h : JoinedIn (robustLocus rawMap) P R) :
      rawOrientation P = rawOrientation R :=
    rawOrientation_constant (isPathConnected_pathComponentIn hp).isConnected.isPreconnected
      pathComponentIn_subset (JoinedIn.refl hp) h
  refine ⟨hconst,fun he => ?_⟩
  rcases raw_square_join_or_reverse ⟨0,hn⟩ hp hq with h|h
  · exact h
  · have hf := hconst h
    rw [he,rawOrientation_reverse _ hq] at hf
    revert hf
    cases rawOrientation Q <;> simp

lemma rawOrientationFiber_nonempty (hn : 1 ≤ n) (b : Bool) :
    (rawOrientationFiber n b).Nonempty := by
  obtain ⟨P,hp⟩ := (raw_square_dense (𝕜 := ℝ) (n := n)).nonempty
  by_cases h : rawOrientation P = b
  · exact ⟨P,hp,h⟩
  let i : Fin n := ⟨0,hn⟩
  refine ⟨rawReverse i P,rawReverse_robust i hp,?_⟩
  rw [rawOrientation_reverse i hp]
  revert h
  cases rawOrientation P <;> cases b <;> simp

theorem rawOrientationFiber_pathConnected (hn : 1 ≤ n) (b : Bool) :
    IsPathConnected (rawOrientationFiber n b) := by
  obtain ⟨P,hp⟩ := rawOrientationFiber_nonempty hn b
  refine ⟨P,hp,fun Q hq => ?_⟩
  obtain ⟨p,hp'⟩ := (raw_square_join_real_iff hn hp.1 hq.1).mpr (hp.2.trans hq.2.symm)
  refine ⟨p,fun t => ⟨hp' t,?_⟩⟩
  have hs : Set.range p ⊆ robustLocus rawMap := by
    rintro _ ⟨s,rfl⟩; exact hp' s
  exact (rawOrientation_constant (isPreconnected_range p.continuous) hs
    (Set.mem_range_self _) ⟨0,p.source⟩).trans hp.2

theorem raw_square_component_eq_orientation (hn : 1 ≤ n)
    (c : ConnectedComponents (robustLocus (rawMap (𝕜 := ℝ) (n := n) (m := n)))) :
    ∃ b, componentSet rawMap c = rawOrientationFiber n b := by
  obtain ⟨P,hp⟩ := componentSet_nonempty _ c
  have hs := componentSet_subset_robustLocus _ c
  have hf : P ∈ rawOrientationFiber n (rawOrientation P) := ⟨hs hp,rfl⟩
  obtain ⟨d,hd⟩ := connected_subset_robustLocus_subset_component rawMap
    (rawOrientationFiber_pathConnected hn (rawOrientation P)).isConnected (fun _ h => h.1)
  have he : d = c := (hd hf).choose_spec.symm.trans hp.choose_spec
  refine ⟨rawOrientation P, Set.Subset.antisymm ?_ (he ▸ hd)⟩
  intro Q hq
  exact ⟨hs hq,rawOrientation_constant (isConnected_componentSet _ c).isPreconnected hs hq hp⟩

/-- Exactly two components, indexed by the actual real frame orientation.
Each component separately has full closed output. -/
theorem raw_square_real_components (hn : 1 ≤ n) :
    ∃ e : ConnectedComponents (robustLocus (rawMap (𝕜 := ℝ) (n := n) (m := n))) ≃ Bool,
      ∀ c, componentSet rawMap c = rawOrientationFiber n (e c) ∧
        rawOutputs ℝ n n c = Set.univ := by
  choose f hf using raw_square_component_eq_orientation hn
  have hi : Function.Injective f := by
    intro a b he
    obtain ⟨P,ha⟩ := componentSet_nonempty _ a
    have hb : P ∈ componentSet rawMap b := by rwa [hf b, ← he, ← hf a]
    exact ha.choose_spec.symm.trans hb.choose_spec
  have hs : Function.Surjective f := by
    intro b
    obtain ⟨P,hP⟩ := rawOrientationFiber_nonempty hn b
    let c := ConnectedComponents.mk (⟨P,hP.1⟩ : robustLocus rawMap)
    have h : P ∈ componentSet rawMap c := ⟨hP.1,rfl⟩
    rw [hf c] at h
    exact ⟨c, h.2.symm.trans hP.2⟩
  exact ⟨Equiv.ofBijective f ⟨hi,hs⟩, fun c => ⟨hf c, raw_square_full_output hn c⟩⟩

theorem raw_square_real_component_count (hn : 1 ≤ n) :
    Nat.card (ConnectedComponents (robustLocus (rawMap (𝕜 := ℝ) (n := n) (m := n)))) = 2 := by
  obtain ⟨e,-⟩ := raw_square_real_components hn
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]

theorem raw_square_complex_pathConnected (hn : 1 ≤ n) :
    IsPathConnected (robustLocus (rawMap (𝕜 := ℂ) (n := n) (m := n))) := by
  obtain ⟨P,hP⟩ := (raw_square_dense (𝕜 := ℂ) (n := n)).nonempty
  exact ⟨P,hP,fun _ hQ => raw_square_join_complex hn hP hQ⟩

theorem raw_square_complex_component_count (hn : 1 ≤ n) :
    Nat.card (ConnectedComponents (robustLocus (rawMap (𝕜 := ℂ) (n := n) (m := n)))) = 1 := by
  have hc := (raw_square_complex_pathConnected hn).isConnected
  obtain ⟨P,hP⟩ := hc.nonempty
  let inst := isPreconnected_iff_preconnectedSpace.mp hc.isPreconnected
  exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance,⟨ConnectedComponents.mk ⟨P,hP⟩⟩⟩

/-- The fixed and adaptive errors vanish in both fields, for every norm
and every positive menu budget. -/
theorem raw_square_errors (hn : 1 ≤ n) (N : RealNorm (HermMat 𝕜 n)) :
    WithNorm.W_inf_norm N (rawOutputs 𝕜 n n) = 0 ∧
      ∀ j ≥ 1, WithNorm.W_norm N (rawOutputs 𝕜 n n) j = 0 :=
  raw_errors_of_full_output N (raw_square_exists_full_output hn)

end StructureCompetition.RankOneAtom
