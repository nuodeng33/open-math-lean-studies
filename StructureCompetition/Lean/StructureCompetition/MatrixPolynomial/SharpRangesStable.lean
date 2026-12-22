module

public import StructureCompetition.MatrixPolynomial.SharpRangesPrivate

/-!
# Private intervals persist under coefficient perturbations

Fix the ordered witnesses before varying the polynomial. Each has
an entire interval of common positive radius that meets exactly its
own increasing branch throughout a single coefficient neighborhood.
-/

@[expose] public section

namespace StructureCompetition.MatrixPolynomial

open Set Filter Topology

variable {P Q : OddPosLeadPoly} {D r : ℕ} {δ : ℝ}

/-- A fixed witness lies in precisely the assigned enlarged range.
Consequently every point of the closed δ-neighborhood of that witness
belongs to precisely that unexpanded closed range. -/
def PrivateIntervals (P : OddPosLeadPoly) (z : Fin r → ℝ) (δ : ℝ) (hδ : 0 ≤ δ) : Prop :=
  (∀ i b, z i ∈ (enlargedRanges P δ hδ b).toSet ↔ b.val = 2*i.val) ∧
  (∀ i b y, |y-z i| ≤ δ → (y ∈ (P.closedRange b).toSet ↔ b.val = 2*i.val)) ∧
  (∀ i b y, |y-z i| < δ → (y ∈ openRange P b ↔ b.val = 2*i.val))

private lemma privateIntervals_of_exclusions {z : Fin r → ℝ} (hδ : 0 ≤ δ)
    (h : ∀ (i : Fin r) b, z i ∈ (enlargedRanges Q δ hδ b).toSet → b.val = 2*i.val) :
    PrivateIntervals Q z δ hδ := by
  have hcl (i : Fin r) (b : Fin (Q.numExtr+1)) (y : ℝ) (hy : |y-z i| ≤ δ) :
      y ∈ (Q.closedRange b).toSet ↔ b.val = 2*i.val := by
    have hne (a : Fin (Q.numExtr+1)) (ha : y ∈ (Q.closedRange a).toSet) : a.val = 2*i.val := by
      apply h
      apply (ClosedInterval.mem_enlarge_iff hδ).mpr
      have hj := abs_le.mp hy
      exact ⟨ha.1.trans (EReal.coe_le_coe_iff.mpr (by linarith)),
        (EReal.coe_le_coe_iff.mpr (by linarith)).trans ha.2⟩
    refine ⟨hne _,fun hb => ?_⟩
    obtain ⟨a,_,ha⟩ := Set.mem_iUnion₂.mp (Q.closedRange_covers_univ (mem_univ y))
    exact (Fin.ext ((hne a ha).trans hb.symm) : a = b) ▸ ha
  refine ⟨fun i b => ⟨h i b,?_⟩,hcl,?_⟩
  · exact fun hb => (Q.closedRange b).subset_enlarge hδ
      ((hcl i b (z i) (by simpa using hδ)).mpr hb)
  intro i b y hy
  refine ⟨fun H => (hcl i b y hy.le).mp (openRange_subset_closedRange Q b H),fun hb => ?_⟩
  obtain ⟨v,hv⟩ := (Q.openInterval_nonempty b).image Q.p.eval
  have hp := abs_lt.mp hy
  rcases lt_trichotomy y v with hlt|he|hgt
  · have hl := (hcl i b (z i-δ) (by rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_nonneg hδ])).mpr hb
    exact mem_openRange_of_between_closedRange Q b hl hv (.inl ⟨by linarith,hlt⟩)
  · exact he.symm ▸ hv
  · have hr := (hcl i b (z i+δ) (by rw [add_sub_cancel_left,abs_of_nonneg hδ])).mpr hb
    exact mem_openRange_of_between_closedRange Q b hr hv (.inr ⟨hgt,by linarith⟩)

/-- The order of choices is z, neighborhood, radius and tolerance,
then all coefficients in the neighborhood. The same tolerance works
for the scalar exclusion and every larger operator test ball. -/
theorem sharp_private_stability (P : OddPosLeadPoly) (hd : P.p.natDegree = D)
    (hsharp : P.tau = (D+1)/2) :
    ∃ z : Fin P.tau → ℝ, StrictMono z ∧
    ∃ U : Set (CoeffVector D), IsOpen U ∧ coeffVector D P.p ∈ U ∧
    ∃ R : ℝ, 0 < R ∧ (∀ i, z i ∈ Icc (-R) R) ∧ ∃ δ : ℝ, ∃ hδ : 0 < δ,
    ∀ a ∈ U, ∃ Q : OddPosLeadPoly, Q.p = fromVector a ∧ Q.p.natDegree = D ∧
      Q.p.derivative.roots.Nodup ∧ Q.p.derivative.roots.card = D-1 ∧ Q.tau = P.tau ∧
      OrderedDescents Q ∧ PrivateIntervals Q z δ hδ.le ∧
      ∀ L ≥ R, tauBall Q L δ hδ.le = P.tau := by
  have hmax : P.tau = (P.p.natDegree+1)/2 := by rwa [hd]
  obtain ⟨z,hz,hpriv⟩ := sharp_private_points hmax
  obtain ⟨R,hR,hzR⟩ := exists_witness_radius z
  obtain ⟨V,hV,δ,hδ,hkeep⟩ := keep_exclusions (criticalValues P) z
  have he := max_tau_all_extrema P hmax
  rw [hd] at he
  obtain ⟨U,hsub,ho,hu⟩ := mem_nhds_iff.mp
    (extrema_and_values_nearby P hd he (U := Set.univ) univ_mem hV)
  refine ⟨z,hz,U,ho,hu,R,hR,hzR,δ,hδ,fun a ha => ?_⟩
  obtain ⟨Q,hQ,hD,hn,_,hv,hs⟩ := hsub ha
  have hh := transfer_excluded_points P Q hδ.le z hn (hkeep _ hv)
  have hI : PrivateIntervals Q z δ hδ.le :=
    privateIntervals_of_exclusions hδ.le (fun i b hb => (hpriv i _).mp (hh b i hb))
  have hsep b i j (hi : z i ∈ (enlargedRanges Q δ hδ.le b).toSet)
      (hj : z j ∈ (enlargedRanges Q δ hδ.le b).toSet) : i = j := by
    have hi' := (hI.1 i b).mp hi
    have hj' := (hI.1 j b).mp hj
    omega
  obtain ⟨ht,hball⟩ := tauBall_sharp_from_witnesses hδ.le hD hsharp z hzR hsep
  have hc := (all_extrema_simple Q (by omega)).2.2
  rw [hD] at hc
  exact ⟨Q,hQ,hD,hs,hc,ht,ordered_descents (by omega),hI,hball⟩

end StructureCompetition.MatrixPolynomial
