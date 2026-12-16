import ParityHistWord
/-! Uniform last-discrepancy charge for *both* acceptance directions.
Group by the prefix through the exceptional step. Within each group
the full ideal tail has multiplicity one, even when the input to the
exceptional letter is unrestricted apart from a strip bound. -/
noncomputable section
namespace MAIS.CoinLine.Parity.History
open Set Metric Finset
variable {ι : Type} {D : Dynamics ι} {n : ℕ} {r s : ℝ} {y : Plane}
  {w : Fin n → ι} {z : ListOf n}

open MeasureTheory
open scoped ENNReal Classical
variable {C κ : ℝ} {j m : ℕ} {P : Guard ι}

theorem before_eq {u : Fin n → ι} {hm : m ≤ n}
    (h : cut w hm = cut u hm) (i : Fin n) (hi : i.val < m) : w i = u i :=
  congrFun h ⟨i.val,hi⟩

theorem cut_cut (h : j ≤ m) (hm : m ≤ n) (w : Fin n → ι) :
    cut (cut w hm) h = cut w (h.trans hm) := rfl

theorem suffix_group (L : Local D) (hk : 0 ≤ D.k) (c : InverseControl D C κ)
    (G : Cone D) (hp : UniqueGuards P) (hj : j ≤ m) (hm : m ≤ n)
    (K : Finset (Fin m → ι)) (A : Finset (Fin n → ι)) (E : (Fin n → ι) → Set Base)
    (U : Set Base) {b : ℝ} (hb : 0 ≤ b)
    (hcost : ∀ u ∈ U, ∀ a v, v ∈ slab D → v.1 = 0 → v.2.1 = u.1 →
      |(base (G.P a v) 0).det|⁻¹ ≤ b)
    (hkf : ∀ w ∈ A, cut w hm ∈ K)
    (hmeas : ∀ w ∈ A, MeasurableSet (E w))
    (he : ∀ w ∈ A, ∀ v ∈ E w, v ∈ clean D w 0 ∧
      keep D P w 0 v m ∧ (run D w 0 v ⟨j,Nat.lt_succ_of_le (hj.trans hm)⟩).2 ∈ U) :
    ∑ w ∈ A, volume (E w) ≤ K.card * (ENNReal.ofReal (b^j) * volume U) := by
  rw [← Finset.sum_fiberwise_of_maps_to hkf]
  have hkk : ∑ _q ∈ K, ENNReal.ofReal (b^j) * volume U =
      K.card * (ENNReal.ofReal (b^j) * volume U) := by
    rw [sum_const,nsmul_eq_mul]
  rw [← hkk]
  apply Finset.sum_le_sum
  intro q _
  let I := A.filter (fun w => cut w hm = q)
  have ha {w} (h : w ∈ I) := (mem_filter.mp h).1
  have hq {w} (h : w ∈ I) : cut w hm = q := (mem_filter.mp h).2
  have hi {w} (h : w ∈ I) : cut w (hj.trans hm) = cut q hj := by
    rw [←cut_cut hj hm,hq h]
  have hmE : ∀ w ∈ I, MeasurableSet (E w) := fun w hw => hmeas w (ha hw)
  have hd : Set.PairwiseDisjoint (↑I : Set (Fin n → ι)) E := by
    intro w hw u hu hne
    apply Set.disjoint_left.mpr
    intro v hv hz
    exact hne (suffix_unique hp (before_eq ((hq hw).trans (hq hu).symm))
      (he w (ha hw) v hv).2.1 (he u (ha hu) v hz).2.1)
  rw [← measure_biUnion_finset hd hmE]
  refine push_prefix (w:=cut q hj) L hk c G (MeasurableSet.biUnion I.countable_toSet hmE)
    ?_ ?_ hb hcost
  · intro v hv
    obtain ⟨w,hw,hv⟩ := Set.mem_iUnion₂.mp hv
    rw [←hi hw]
    exact cut_clean (hj.trans hm) (he w (ha hw) v hv).1
  · rintro _ ⟨v,hv,rfl⟩
    obtain ⟨w,hw,hv⟩ := Set.mem_iUnion₂.mp hv
    rw [←hi hw,cut_term]
    exact (he w (ha hw) v hv).2.2

end MAIS.CoinLine.Parity.History

