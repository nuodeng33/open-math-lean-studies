module

public import SignCompetition.Circuit
public import SignBudget.Stretch
public import SignBudget.Smooth

/-!
The same sign target is tested on nested bands. The gap family may be
infinite or open. The stretch estimate is uniform over the entire graph,
even for weights going to infinity. It justifies the order of infima and
suprema without assuming the existence of an optimal program.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Filter Topology SignBudget

namespace SignCompetition

structure Gaps (D : Set ℝ) : Prop where
  ne : D.Nonempty
  valid : D ⊆ Ioo (0 : ℝ) 1

variable {m : ℕ} {D : Set ℝ} {A : Set (Params m)} {ε η : ℝ}

lemma Gaps.bdd (h : Gaps D) : BddBelow D := ⟨0, fun _ hδ => (h.valid hδ).1.le⟩

lemma Gaps.lt (h : Gaps D) : sInf D < 1 := by
  obtain ⟨δ, hδ⟩ := h.ne
  exact (csInf_le h.bdd hδ).trans_lt (h.valid hδ).2

lemma fits_mono {p : Poly} {a b : ℝ} (hf : Fits p a ε) (hab : a ≤ b) (he : ε ≤ η) :
    Fits p b η :=
  ⟨hf.1.trans he, fun x hx => by
    obtain ⟨h₁, h₂⟩ := hf.2 x ⟨hab.trans hx.1, hx.2⟩
    exact ⟨h₁.trans he, h₂.trans he⟩⟩

/-- The union of available weights may be completely arbitrary.
Choosing the program separately at every gap gives no better uniform
infimum than a constant program from the very same set. -/
theorem freeze (h : Gaps D)
    (ha : ∀ δ ∈ D, ∃ z ∈ A, Fits (program m z) δ ε) (hη : ε < η) :
    ∃ z ∈ A, Fits (program m z) (sInf D) η := by
  obtain ⟨δ₀, h₀⟩ := h.ne
  obtain ⟨_, _, hf⟩ := ha δ₀ h₀
  obtain ⟨r, hr, hr'⟩ := exists_between hη
  let K (t : ℝ) := ((1-sInf D)/(1-t))^(2*(2^m)^2 : ℕ) * r
  have hd := (sub_pos.mpr h.lt).ne'
  have hc : ContinuousAt K (sInf D) := by
    unfold K
    fun_prop (disch := exact hd)
  have hK : K (sInf D) < η := by simpa [K, div_self hd] using hr'
  obtain ⟨δ, hk, hδ⟩ := mem_closure_iff_nhds.mp (csInf_mem_closure h.ne h.bdd) _
    (hc (gt_mem_nhds hK))
  obtain ⟨z, hz, he⟩ := ha δ hδ
  have hfit : Fits (program m z) (1-(1-δ)) r := by
    rw [sub_sub_cancel]
    exact fits_mono he le_rfl hr.le
  have ht := Stretch.expand_fits (sub_pos.mpr (h.valid hδ).2)
    (sub_le_sub_left (csInf_le h.bdd hδ) 1) (program_feasible m z).bound
    (hf.1.trans_lt hr) hfit
  rw [sub_sub_cancel] at ht
  exact ⟨z, hz, fits_mono ht le_rfl (le_of_lt (show K δ < η from hk))⟩

def value (A : Set (Params m)) (δ : ℝ) :=
  Metric.infDist (goal δ) (output m δ '' A)

theorem value_le {δ : ℝ} {z : Params m} (hz : z ∈ A) (he : Fits (program m z) δ ε) :
    value A δ ≤ ε :=
  (Metric.infDist_le_dist_of_mem (mem_image_of_mem _ hz)).trans (dist_le_iff.mpr he)

theorem fixed_near (hn : A.Nonempty) {δ : ℝ} (he : value A δ < ε) :
    ∃ z ∈ A, Fits (program m z) δ ε := by
  obtain ⟨_, ⟨z, hz, rfl⟩, h⟩ := (Metric.infDist_lt_iff (hn.image (output m δ))).mp he
  exact ⟨z, hz, dist_le_iff.mp h.le⟩

theorem value_antitone (hn : A.Nonempty) : Antitone (value A) := by
  intro a b hab
  apply (Metric.le_infDist (hn.image (output m a))).mpr
  rintro _ ⟨z, hz, rfl⟩
  exact value_le hz (fits_mono (dist_le_iff.mp le_rfl) hab le_rfl)

/-- An actual constant choice works with every strictly positive slack. -/
theorem uniform_near (h : Gaps D) (hn : A.Nonempty) (he : value A (sInf D) < ε) :
    ∃ z ∈ A, ∀ δ ∈ D, Fits (program m z) δ ε := by
  obtain ⟨z, hz, hf⟩ := fixed_near hn he
  exact ⟨z, hz, fun _ hδ => fits_mono hf (csInf_le h.bdd hδ) le_rfl⟩

theorem value_isLUB (h : Gaps D) (hn : A.Nonempty) :
    IsLUB (value A '' D) (value A (sInf D)) := by
  constructor
  · rintro _ ⟨δ, hδ, rfl⟩
    exact value_antitone hn (csInf_le h.bdd hδ)
  · intro r hr
    apply le_of_forall_gt_imp_ge_of_dense
    intro η hη
    obtain ⟨s, hs, hs'⟩ := exists_between hη
    obtain ⟨_, hz, he⟩ := freeze (A := A) h
      (fun _ hδ => fixed_near hn ((hr (mem_image_of_mem _ hδ)).trans_lt hs)) hs'
    exact value_le hz he

theorem worst_gap (h : Gaps D) (hn : A.Nonempty) :
    sSup (value A '' D) = value A (sInf D) :=
  (isLUB_csSup (h.ne.image _) ⟨_, (value_isLUB h hn).1⟩).unique (value_isLUB h hn)

/-- Uniform bounds with one program fixed once and for all. -/
def fixedBounds (D : Set ℝ) (A : Set (Params m)) : Set ℝ :=
  {r | ∃ z ∈ A, ∀ δ ∈ D, Fits (program m z) δ r}

theorem fixed_isGLB (h : Gaps D) (hn : A.Nonempty) :
    IsGLB (fixedBounds D A) (value A (sInf D)) := by
  constructor
  · rintro r ⟨_, hz, hf⟩
    apply (value_isLUB h hn).2
    rintro _ ⟨δ, hδ, rfl⟩
    exact value_le hz (hf δ hδ)
  · intro r hr
    exact le_of_forall_gt_imp_ge_of_dense fun _ he => hr (uniform_near h hn he)

theorem minimax (h : Gaps D) (hn : A.Nonempty) :
    sInf (fixedBounds D A) = sSup (value A '' D) := by
  rw [worst_gap h hn]
  have he : (fixedBounds D A).Nonempty := ⟨_, uniform_near h hn (lt_add_one _)⟩
  exact (isGLB_csInf he ⟨_, (fixed_isGLB h hn).1⟩).unique (fixed_isGLB h hn)

theorem value_univ (m : ℕ) (δ : ℝ) : value (univ : Set (Params m)) δ = E m δ := by
  rw [value, image_univ, distance_to_programs]

theorem original_minimax (m : ℕ) (h : Gaps D) :
    sInf (fixedBounds D (univ : Set (Params m))) = sSup (MF01.optimal m '' D) ∧
    sSup (MF01.optimal m '' D) = E m (sInf D) := by
  have he : MF01.optimal m '' D = value (univ : Set (Params m)) '' D := by
    apply Set.image_congr
    intro δ hδ
    rw [value_univ, MF01.optimal_eq m (h.valid hδ).1 (h.valid hδ).2]
  rw [he]
  exact ⟨minimax h univ_nonempty, (worst_gap h univ_nonempty).trans (value_univ m _)⟩

theorem full_interval (m : ℕ) :
    sSup (MF01.optimal m '' Ioo (0 : ℝ) 1) = 1 ∧
    ∃ z : Params m, ∀ δ ∈ Ioo (0 : ℝ) 1, Fits (program m z) δ 1 := by
  have h : Gaps (Ioo (0 : ℝ) 1) := ⟨nonempty_Ioo.mpr zero_lt_one, Subset.rfl⟩
  obtain ⟨z, hz⟩ := compile (feasible_zero m)
  exact ⟨by rw [(original_minimax m h).2, csInf_Ioo zero_lt_one, Bell.error_zero],
    z, by simp [hz, Fits]⟩

end SignCompetition
