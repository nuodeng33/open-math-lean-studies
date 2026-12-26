module

public import SignCompetition.Images
public import SignCompetition.Competition

/-!
A single choice of approximating weights works for an entire loss
profile. In particular the component itself is fixed before the gap
is known. The weights inside that component may depend on the program
whose profile is to be approximated and the requested tolerance.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set SignBudget StructureCompetition
namespace SignCompetition.Four

theorem mirror_dist {b : ℝ} (u : Trace b) :
    dist (mirror u) (goal b) = dist u (goal b) := by
  have eq (x : Icc b 1) :
      dist (mirror u x) (goal b x) = dist (u x) (goal b x) := by
    change dist (-(u x).2, -(u x).1) ((1:ℝ), (-1:ℝ)) =
      dist (u x) (1, -1)
    rw [Prod.dist_eq, Prod.dist_eq]
    dsimp only
    have h : dist (-(u x).2) 1 = dist (u x).2 (-1) := by
      simpa only [neg_neg] using dist_neg_neg (u x).2 (-1)
    rw [h, dist_neg_neg, max_comm]
  apply le_antisymm
  · apply (ContinuousMap.dist_le dist_nonneg).mpr
    intro x
    rw [eq]
    exact ContinuousMap.dist_apply_le_dist _
  · apply (ContinuousMap.dist_le dist_nonneg).mpr
    intro x
    rw [← eq]
    exact ContinuousMap.dist_apply_le_dist _

def restrict {δ : ℝ} (hd : 0 ≤ δ) (u : Trace 0) : Trace δ :=
  u.comp ⟨fun x => ⟨x.val, hd.trans x.property.1, x.property.2⟩, by fun_prop⟩

theorem restrict_dist {δ : ℝ} (hd : 0 ≤ δ) (u v : Trace 0) :
    dist (restrict hd u) (restrict hd v) ≤ dist u v := by
  apply (ContinuousMap.dist_le dist_nonneg).mpr
  intro x
  exact ContinuousMap.dist_apply_le_dist (f := u) (g := v) ⟨x.val, hd.trans x.property.1, x.property.2⟩

def Tracks (A : Set (Params 4)) : Prop :=
  ∀ p, Feasible 4 p → ∀ η : ℝ, 0 < η →
    ∃ z ∈ A, ∀ δ ∈ Ioo (0 : ℝ) 1,
      |MF01.worst p δ - MF01.worst (program 4 z) δ| < η

theorem tracks_of_covers {A : Set (Params 4)} (hc : Covers 0 (output 4 0 '' A)) :
    Tracks A := by
  intro p hp η hη
  obtain ⟨w, rfl⟩ := compile hp
  have h : ∃ u ∈ closure (output 4 0 '' A), ∀ (δ : ℝ) (hd : 0 < δ) (_ : δ < 1),
      MF01.worst (program 4 w) δ = dist (restrict hd.le u) (goal δ) := by
    rcases hc (output 4 0 w) (subset_closure (mem_range_self w)) with h | h
    · exact ⟨_, h, fun _ hd h1 => by
        rw [← dist_eq_worst hd h1, dist_comm]; rfl⟩
    · refine ⟨_, h, fun δ hd h1 => ?_⟩
      change _ = dist (mirror (output 4 δ w)) (goal δ)
      rw [mirror_dist, ← dist_eq_worst hd h1, dist_comm]
      rfl
  obtain ⟨u, hu, hmatch⟩ := h
  obtain ⟨_, ⟨z, hz, rfl⟩, hnear⟩ := Metric.mem_closure_iff.mp hu η hη
  refine ⟨z, hz, ?_⟩
  intro δ hδ
  rw [hmatch δ hδ.1 hδ.2, ← dist_eq_worst hδ.1 hδ.2, dist_comm (goal δ)]
  exact (abs_dist_sub_le (restrict hδ.1.le u) (restrict hδ.1.le (output 4 0 z))
    (goal δ)).trans_lt ((restrict_dist _ _ _).trans_lt hnear)

theorem Tracks.exact_value {A : Set (Params 4)} (ht : Tracks A)
    {δ : ℝ} (hd : 0 < δ) (h1 : δ < 1) :
    value A δ = MF01.optimal 4 δ := by
  rw [MF01.optimal_eq 4 hd h1]
  apply le_antisymm
  · apply le_E
    intro p hp ε he
    apply le_of_forall_pos_lt_add
    intro η hη
    obtain ⟨z, hz, h⟩ := ht p hp η hη
    have hv := value_le hz (MF01.worst_fits (program 4 z) hd h1)
    linarith [(abs_lt.mp (h δ ⟨hd,h1⟩)).1, MF01.worst_le hd h1 he]
  · obtain ⟨z, hz, _⟩ := ht 0 (feasible_zero 4) 1 zero_lt_one
    apply (Metric.le_infDist (image_nonempty.mpr ⟨z, hz⟩)).mpr
    rintro _ ⟨q, _, rfl⟩
    exact E_le (program_feasible 4 q) (dist_le_iff.mp le_rfl)

theorem Tracks.strict {A : Set (Params 4)} (ht : Tracks A)
    {δ ε : ℝ} (hd : 0 < δ) (h1 : δ < 1) (he : E 4 δ < ε) :
    ∃ z ∈ A, MF01.worst (program 4 z) δ < ε := by
  obtain ⟨r, hr, hr'⟩ := exists_between he
  obtain ⟨z, hz, _⟩ := ht 0 (feasible_zero 4) 1 zero_lt_one
  obtain ⟨w, hw, hf⟩ := fixed_near (A := A) ⟨z, hz⟩ (δ := δ) (ε := r)
    (by rw [ht.exact_value hd h1, MF01.optimal_eq 4 hd h1]; exact hr)
  exact ⟨w, hw, (MF01.worst_le hd h1 hf).trans_lt hr'⟩

end SignCompetition.Four
