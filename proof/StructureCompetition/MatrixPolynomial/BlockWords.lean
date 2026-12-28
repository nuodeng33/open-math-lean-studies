module

public import StructureCompetition.MatrixPolynomial.BlockPacking

@[expose] public section

open scoped Topology Matrix.Norms.L2Operator
open Filter

namespace StructureCompetition.MatrixPolynomial


/-- Saturating a separating family by any equally small cover pairs every
label to a witness. Hence a point on the sphere must be covered by a
boundary label whenever it cannot share a label with an interior witness. -/
theorem witness_of_separation {X C I : Type*} [PseudoMetricSpace X] [Zero X] [ProperSpace X]
    [Finite C] [Nonempty C] [Finite I] [Nonempty I] {S : C → Set X}
    {R δ : ℝ} (hR : 0 < R) (edge : I → Prop) (point : I → X)
    (hin : ∀ w, point w ∈ Metric.closedBall 0 R)
    (hb : ∀ w, edge w → point w ∈ Metric.sphere 0 R)
    (hsep : ∀ c v w, strategyErr S c (point v) ≤ δ → strategyErr S c (point w) ≤ δ → v = w)
    (hex : ∀ c w x, x ∈ Metric.sphere 0 R →
      strategyErr S c (point w) ≤ δ → strategyErr S c x ≤ δ → edge w)
    (hW : W S (Metric.closedBall 0 R) (Nat.card I) ≤ δ) :
    Nonempty (BlockWitness S R δ I edge) := by
  classical
  have hk : (Metric.closedBall (0 : X) R).Nonempty := ⟨0,Metric.mem_closedBall_self hR.le⟩
  obtain ⟨T,-,ht,hcov⟩ :=
    (W_le_iff_closed_nbhd_cover S (isCompact_closedBall _ _) hk
      (show 1 ≤ Nat.card I from Nat.card_pos) δ).mp hW
  have hx (w : I) : ∃ c ∈ T, strategyErr S c (point w) ≤ δ := by
    obtain ⟨c,hc,he⟩ := Set.mem_iUnion₂.mp (hcov (hin w))
    exact ⟨c,hc,he⟩
  choose c hc he using hx
  let f : I → ↥T := fun w => ⟨c w,hc w⟩
  have hi : Function.Injective f := by
    intro v w h
    have hcw : c v = c w := congrArg Subtype.val h
    exact hsep (c v) v w (he v) (hcw.symm ▸ he w)
  have ho : Function.Surjective f :=
    ((Nat.bijective_iff_injective_and_card f).mpr
      ⟨hi,le_antisymm (Nat.card_le_card_of_injective _ hi)
        (by rwa [Nat.card_eq_fintype_card (α := ↥T), Fintype.card_coe])⟩).2
  refine ⟨⟨point,c,hin,hb,hsep,?_⟩⟩
  intro x h
  obtain ⟨d,hd,hx⟩ := Set.mem_iUnion₂.mp (hcov h)
  obtain ⟨w,hw⟩ := ho ⟨d,hd⟩
  have hdw : c w = d := congrArg Subtype.val hw
  have her : strategyErr S (c w) x ≤ δ := by rw [hdw]; exact hx
  exact ⟨w, her, fun hxs => hex (c w) w x hxs (he w) her⟩

/-- A word uses at least one endpoint letter. For τ = 1 its sole
letter is the left endpoint, so every nonempty word qualifies. -/
def edgeWord {n τ : ℕ} (w : MonoWord n τ) : Prop :=
  ∃ i : Fin n, (w.val i).val = 0 ∨ (w.val i).val = τ - 1

lemma edgeWord_nonempty {n τ : ℕ} (hn : 1 ≤ n) (ht : 1 ≤ τ) :
    ∃ w : MonoWord n τ, edgeWord w :=
  ⟨⟨fun _ => ⟨0,ht⟩,monotone_const⟩,⟨0,hn⟩,Or.inl rfl⟩

def edgeWord_equiv {n τ : ℕ} (ht : 1 ≤ τ) :
    {w : MonoWord n τ // edgeWord w} ≃ SphereMonoWord n τ ht :=
  Equiv.subtypeEquivRight (fun w => by
    unfold edgeWord
    simp only [Fin.ext_iff, exists_or])

theorem interior_word_count (n τ : ℕ) (hn : 1 ≤ n) (ht : 1 ≤ τ) :
    Nat.card {w : MonoWord n τ // ¬edgeWord w} =
      if τ ≤ 2 then 0 else Nat.choose (n + τ - 3) n := by
  by_cases h : τ ≤ 2
  · rw [ite_eq_left h]
    have hi : IsEmpty {w : MonoWord n τ // ¬edgeWord w} := by
      refine ⟨fun w => w.2 ⟨⟨0,hn⟩,?_⟩⟩
      have := (w.1.1 ⟨0,hn⟩).2
      omega
    simp
  · rw [ite_eq_right h]
    have he := (Nat.card_congr (edgeWord_equiv (n := n) ht)).trans
      (card_sphereMonoWord n τ (by omega))
    have hle : Nat.choose (n + τ - 3) n ≤ Nat.choose (n + τ - 1) n :=
      Nat.choose_le_choose n (by omega)
    rw [card_bdry, card_monoWord _ _ ht] at he
    have hi := Nat.card_le_card_of_injective
      (Subtype.val : {w : MonoWord n τ // ¬edgeWord w} → MonoWord n τ) Subtype.val_injective
    rw [card_monoWord _ _ ht] at hi
    omega

lemma spectrum_hits_endpoint {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} {R : ℝ}
    (hR : 0 < R) (hn : 1 ≤ n) {Y : HermitianMat 𝕜 n} (hy : Y ∈ Metric.sphere 0 R) :
    ∃ i, HermitianMat.sortedEig Y i = -R ∨ HermitianMat.sortedEig Y i = R := by
  rw [Metric.mem_sphere,Subtype.dist_eq,show (0 : HermitianMat 𝕜 n).1 = 0 from rfl,
    dist_zero_right] at hy
  let S := Finset.univ.image (fun i : Fin n => |HermitianMat.sortedEig Y i|)
  have hs : S.Nonempty := Finset.image_nonempty.mpr ⟨⟨0,hn⟩,Finset.mem_univ _⟩
  obtain ⟨i,-,hi⟩ := Finset.mem_image.mp (Finset.max'_mem S hs)
  have hmax : ‖Y.val‖ ≤ S.max' hs :=
    (HermitianMat.opNorm_le_iff Y (hi ▸ abs_nonneg _)).mpr (fun j =>
      Finset.le_max' S _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
  have hle := (HermitianMat.opNorm_le_iff Y hR.le).mp hy.le i
  have he : |HermitianMat.sortedEig Y i| = R :=
    le_antisymm hle (hy.symm.trans_le (hmax.trans_eq hi.symm))
  exact ⟨i,(abs_eq hR.le).mp he |>.symm⟩

/-- No packed witness without an endpoint can share a closed
δ-neighborhood with a boundary target. This assertion uses the very
same greedy interval witnesses as the ball problem. -/
theorem block_witness_exists (𝕜 : Type*) [RCLike 𝕜] {n : ℕ} (P : OddPosLeadPoly)
    (hn : 1 ≤ n) {R δ : ℝ} (hR : 0 < R) (hδ : 0 ≤ δ) :
    Nonempty (BlockWitness (compOutputs (𝕜 := 𝕜) (n := n) P) R δ
      (MonoWord n (tauBall P R δ hδ)) edgeWord) := by
  let τ := tauBall P R δ hδ
  have ht : 1 ≤ τ := tauBall_pos P hR hδ
  have hcov : IsIntervalCover (enlargedRanges P δ hδ) (Set.Icc (-R) R) Finset.univ :=
    (Set.subset_univ _).trans (enlargedRanges_cover_univ P hδ)
  obtain ⟨z,hz,hr,hsep,hfirst,hlast⟩ :=
    greedy_witnesses_Icc (enlargedRanges P δ hδ) (by linarith : -R ≤ R) hcov
  let Y := fun w : MonoWord n τ => HermitianMat.diag (𝕜 := 𝕜) (fun i => z (w.1 i))
  have eig (w : MonoWord n τ) : HermitianMat.sortedEig (Y w) = fun i => z (w.1 i) :=
    HermitianMat.sortedEig_diag (fun _ _ h => hz.monotone (w.2 h))
  have inside (w : MonoWord n τ) : Y w ∈ Metric.closedBall 0 R := by
    rw [Metric.mem_closedBall, Subtype.dist_eq, show (0 : HermitianMat 𝕜 n).1 = 0 from rfl,
      dist_zero_right, HermitianMat.opNorm_le_iff _ hR.le]
    intro i; rw [eig]
    exact abs_le.mpr (hr (w.1 i))
  have hpoint (k : Fin τ) (hk : k.val = 0 ∨ k.val = τ - 1) : |z k| = R := by
    by_cases h : k.val = 0
    · rw [show k = ⟨0,ht⟩ from Fin.ext h, hfirst ht, abs_neg, abs_of_pos hR]
    · have ht2 : 2 ≤ τ := by omega
      rw [show k = ⟨τ-1, by omega⟩ from Fin.ext (hk.resolve_left h), hlast ht2, abs_of_pos hR]
  have he (w : MonoWord n τ) (hw : edgeWord w) : Y w ∈ Metric.sphere 0 R := by
    obtain ⟨i,hi⟩ := hw
    have he' := (HermitianMat.opNorm_le_iff (Y w) (norm_nonneg _)).mp le_rfl i
    rw [eig] at he'
    rw [Metric.mem_sphere]
    apply le_antisymm (Metric.mem_closedBall.mp (inside w))
    rw [Subtype.dist_eq,show (0 : HermitianMat 𝕜 n).1 = 0 from rfl,dist_zero_right]
    exact (hpoint _ hi).symm.trans_le he'
  have hletter (c) (w : MonoWord n τ)
      (hw : strategyErr (compOutputs P) c (Y w) ≤ δ) (i : Fin n) :
      z (w.1 i) ∈ (enlargedRanges P δ hδ (componentWord P c i)).toSet := by
    have h := sortedEig_mem_enlarge_of_strategyErr_le P c hδ hw i
    rw [eig] at h
    exact h
  have inst : Nonempty (MonoWord n τ) := ⟨(edgeWord_nonempty hn ht).choose⟩
  refine witness_of_separation hR edgeWord Y inside he ?_ ?_ ?_
  · intro c v w hv hw
    exact Subtype.ext (funext fun i => hsep (componentWord P c i) (v.1 i) (w.1 i)
      (hletter c v hv i) (hletter c w hw i))
  · intro c w x hx hw hcx
    obtain ⟨i,hi⟩ := spectrum_hits_endpoint hR hn hx
    have hmem := sortedEig_mem_enlarge_of_strategyErr_le P c hδ hcx i
    refine ⟨i,?_⟩
    rcases hi with hl|hu
    · rw [hl, ← hfirst ht] at hmem
      exact Or.inl (congrArg Fin.val (hsep (componentWord P c i) (w.1 i) ⟨0,ht⟩
        (hletter c w hw i) hmem))
    · by_cases ht2 : 2 ≤ τ
      · rw [hu, ← hlast ht2] at hmem
        exact Or.inr (congrArg Fin.val (hsep (componentWord P c i) (w.1 i)
          (⟨τ-1,by omega⟩ : Fin τ) (hletter c w hw i) hmem))
      · exact Or.inl (by have := (w.1 i).2; omega)
  · rw [W_le_iff_ball P hR hδ Nat.card_pos, card_monoWord _ _ ht]

end StructureCompetition.MatrixPolynomial
