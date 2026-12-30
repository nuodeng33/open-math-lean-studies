import KSFinalMetricProjection

namespace KSFinal
noncomputable section
open Forms
variable {K N I : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Fintype N] [DecidableEq N]

namespace Family
variable (F : Family K I (Square K N))


variable [DecidableEq I] [Fintype I] [Invertible (2:K)]
    (C : (Square K N)ˣ) (hc : C.val.transpose = -C.val)
    (hf : ∀ i, (adjoint C hc).ρ (F.E i) = F.E i)
    (hd : Fintype.card I = 9) (hn : Fintype.card N = 32)
    (G : Energy K (Square K N)) (hg : F.Adapted (adjoint C hc) G)

include hf hd hn hg

/-- One fixed pair is an obstruction for the one fixed target. Both
    witnesses are words, and equality forces two midpoint outputs. -/
theorem half_witness (j : I) :
    let P := (eraseAxis F j).proj (tr K N)
    ∃ s t : Finset I, s.card = 4 ∧ t.card = 4 ∧ j ∈ s ∧ Disjoint s t ∧
      ∀ A ∈ F.zeroReads C hc j,
        (∀ e : K, 0 ≤ e → G.within A P e → (2:K)⁻¹ ≤ e) ∧
        (G.within A P (2:K)⁻¹ →
          A (F.word s).val = (2:K)⁻¹ • (F.word s).val ∧
          A ((F.word t).val*(F.word s).val) =
            (2:K)⁻¹ • ((F.word t).val*(F.word s).val)) := by
  obtain ⟨s,t,hs,ht,hj,hst,h0,h1,ha⟩ := F.opposed C hc hf hd hn j
  obtain ⟨c,hc',ht'⟩ := hg.word_similar t.toList
  have : Nonempty N := Fintype.card_pos_iff.mp (by omega)
  let P := (eraseAxis F j).proj (tr K N)
  let T := LinearMap.mulLeft K (F.word t).val
  let x := (F.word s).val
  exact ⟨s,t,hs,ht,hj,hst,fun A h => ⟨fun e =>
    G.lower A P T x (F.word s).isUnit.ne_zero e c hc' ht' h0 h1 (ha A h),
    G.at_half A P T x c hc' ht' h0 h1 (ha A h)⟩⟩

theorem exact_half (j : I) (e : K) (he : 0 ≤ e) :
    (∃ A ∈ F.zeroReads C hc j, G.within A ((eraseAxis F j).proj (tr K N)) e) ↔
      (2:K)⁻¹ ≤ e := by
  obtain ⟨s,t,_,_,_,_,h0,h1,ha⟩ := F.opposed C hc hf hd hn j
  obtain ⟨c,hc',ht'⟩ := hg.word_similar t.toList
  have : Nonempty N := Fintype.card_pos_iff.mp (by omega)
  exact G.threshold _ (LinearMap.mulLeft K (F.word t).val) (F.word s).val
    (F.word s).isUnit.ne_zero e c hc' ht' h0 h1 _
      (F.orthogonal_eight C hc hf hd hn G hg j) ha he

omit hg in
theorem joint_half :
    ∃ G : Energy K (Square K N), F.Adapted (adjoint C hc) G ∧
      ∀ j : I, ∀ e : K, 0 ≤ e →
        ((∃ A ∈ F.zeroReads C hc j, G.within A ((eraseAxis F j).proj (tr K N)) e) ↔
          (2:K)⁻¹ ≤ e) := by
  obtain ⟨G,hG⟩ := F.adapted_exists _ hf
  exact ⟨G,hG,F.exact_half C hc hf hd hn G hG⟩

end Family

end
end KSFinal
