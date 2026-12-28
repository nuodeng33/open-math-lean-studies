module

public import StructureCompetition.SharedReadout.Frame

/-!
# A finite library of equally spaced projective directions

SHARED-READOUT.md §1. For every unit target, a single fixed list of
k spaces attains the upper bound sin(π/(2k)). The spaces used by
other admissible strategies need not contain the given prefix.
-/

@[expose] public section

namespace StructureCompetition.SharedReadout
open Real Set Module
open scoped RealInnerProductSpace
noncomputable section

def midpointNode (a r : ℝ) (j : ℕ) : ℝ := a + (2 * (j:ℝ) + 1) * r

/-- Cover by k intervals of radius r, including both endpoints. -/
theorem midpoint_mesh {k : ℕ} (hk : 0 < k) {r a t : ℝ}
    (ht : t ∈ Icc a (a + 2 * (k:ℝ) * r)) :
    ∃ i : Fin k, |t - midpointNode a r i.val| ≤ r := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases ht with ⟨hl,hu⟩
    rw [Nat.cast_succ] at hu
    by_cases h : 0 < k ∧ t ≤ a + 2 * (k:ℝ) * r
    · obtain ⟨j,hj⟩ := ih h.1 ⟨hl,h.2⟩
      exact ⟨j.castSucc,hj⟩
    have hm : a + 2 * (k:ℝ) * r ≤ t := by
      rcases k.eq_zero_or_pos with e | e
      · simpa [e] using hl
      · exact le_of_not_ge (fun q => h ⟨e,q⟩)
    refine ⟨Fin.last k,?_⟩
    rw [midpointNode,Fin.val_last,abs_le]
    constructor <;> linarith

lemma sin_bound {x r : ℝ} (hx : |x| ≤ r) (hr : r ≤ π/2) : |sin x| ≤ sin r := by
  have h : sin |x| ≤ sin r := sin_le_sin_of_le_of_le_pi_div_two
    ((neg_nonpos.mpr pi_div_two_pos.le).trans (abs_nonneg _)) hr hx
  have h' : 0 ≤ sin r := sin_nonneg_of_nonneg_of_le_pi
    ((abs_nonneg _).trans hx) (hr.trans (half_lt_self pi_pos).le)
  rcases le_total 0 x with h₀ | h₀
  · rw [abs_of_nonneg h₀] at h
    exact abs_le.mpr ⟨(neg_nonpos.mpr h').trans
      (sin_nonneg_of_nonneg_of_le_pi h₀ ((le_abs_self x).trans
        (hx.trans (hr.trans (half_lt_self pi_pos).le)))),h⟩
  rw [abs_of_nonpos h₀,sin_neg] at h
  refine abs_le.mpr ⟨neg_le.mp h,?_⟩
  have h₁ := sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr h₀)
    ((neg_le_abs x).trans (hx.trans (hr.trans (half_lt_self pi_pos).le)))
  rw [sin_neg] at h₁
  exact (neg_nonneg.mp h₁).trans h'

theorem direction_mesh {k : ℕ} (hk : 0 < k) {t : ℝ} (ht : t ∈ Icc (0:ℝ) π) :
    ∃ i : Fin k, |sin (t - midpointNode 0 (radius k) i.val)| ≤ sin (radius k) := by
  have h : 0 + 2 * (k:ℝ) * radius k = π := by
    unfold radius
    have hk' : (k:ℝ) ≠ 0 := by positivity
    field_simp
    exact zero_add _
  obtain ⟨i,hi⟩ := midpoint_mesh hk (h.symm ▸ ht :
    t ∈ Icc (0:ℝ) (0 + 2 * (k:ℝ) * radius k))
  exact ⟨i,sin_bound hi (radius_le_half_pi hk)⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {V W L S : Space E} {A : Set (Space E)} {k : ℕ}

/-- Each direction admits an exact readout together with V. -/
def extendsThrough (V W : Space E) (A : Set (Space E)) : Prop :=
  ∀ z ∈ W, ∃ S ∈ A, V ≤ S ∧ z ∈ S

lemma family_exists (h : extendsThrough V W A) : A.Nonempty := by
  obtain ⟨S,hS,_⟩ := h 0 W.zero_mem
  exact ⟨S,hS⟩

lemma adaptive_through (h : extendsThrough V W A) : adaptive W A = 0 := by
  apply adaptive_zero
  intro x
  obtain ⟨S,hS,_,hx⟩ := h x x.property
  exact ⟨S,hS,hx⟩

lemma chooseLoss_attained (hk : 0 < k) (T : Fin k → Space E) (x : E) :
    ∃ i, loss (T i) x = chooseLoss T x := by
  let : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  obtain ⟨i,_,hi⟩ := Finset.univ.exists_min_image (fun j => loss (T j) x)
    Finset.univ_nonempty
  exact ⟨i,le_antisymm (le_ciInf fun j => hi j (Finset.mem_univ j)) (chooseLoss_le T x i)⟩

variable [FiniteDimensional ℝ E]

lemma loss_norm (S : Space E) (x : E) : loss S x = ‖x - S.starProjection x‖ := by
  rw [← dist_eq_norm,S.dist_starProjection_eq_infDist]
  rfl

lemma loss_add_smul {v : E} (hv : v ∈ S) (r : ℝ) (x : E) :
    loss S (v + r • x) = |r| * loss S x := by
  rw [loss_norm,loss_norm,map_add,map_smul,Submodule.starProjection_eq_self_iff.mpr hv,
    add_sub_add_left_eq_sub,← smul_sub,norm_smul,Real.norm_eq_abs]

lemma loss_smul (S : Space E) (r : ℝ) (x : E) :
    loss S (r • x) = |r| * loss S x := by
  simpa only [zero_add] using loss_add_smul (S.zero_mem) r x

theorem loss_incident (f : Frame L) {s : ℝ} (h : direction f s ∈ S) (t : ℝ) :
    loss S (direction f t) = |sin (t-s)| * loss S (tangent f s) := by
  rw [rotate f s t,loss_add_smul (S.smul_mem _ h)]

theorem worst_from_circle (h : V ≤ W) (f : Frame (Vᗮ ⊓ W))
    {T : Fin k → Space E} (hV : ∀ i, V ≤ T i) {r : ℝ} (hr : 0 ≤ r)
    (hT : ∀ t ∈ Icc (0:ℝ) π, ∃ i, loss (T i) (direction f t) ≤ r) :
    worst W T ≤ r := by
  apply worst_le hr
  intro z hz
  obtain ⟨v,hv,t,ht,a,ha,he⟩ := decompose_target h f z.property hz
  obtain ⟨i,hi⟩ := hT t ht
  refine ⟨i,?_⟩
  rw [he,loss_add_smul (hV i hv)]
  exact (mul_le_of_le_one_left (loss_nonneg _ _) ha).trans hi

theorem worst_circle_iff (h : V ≤ W) (f : Frame (Vᗮ ⊓ W)) (hk : 0 < k)
    {T : Fin k → Space E} (hV : ∀ i, V ≤ T i) {r : ℝ} (hr : 0 ≤ r) :
    worst W T ≤ r ↔ ∀ t ∈ Icc (0:ℝ) π, ∃ i, loss (T i) (direction f t) ≤ r := by
  refine ⟨?_,worst_from_circle h f hV hr⟩
  intro he t _
  obtain ⟨i,hi⟩ := chooseLoss_attained hk T (direction f t)
  refine ⟨i,hi.trans_le ?_⟩
  exact (chooseLoss_le_worst hk T (⟨direction f t,(direction_mem f t).2⟩ : W)
    (direction_unit f t)).trans he

/-- The actual list is chosen independently of the target. -/
theorem equal_list (h : V ≤ W) (hd : finrank ℝ V + 2 = finrank ℝ W)
    (hA : extendsThrough V W A) (hk : 0 < k) :
    ∃ T : Fin k → A, (∀ i, V ≤ (T i).val) ∧
      worst W (fun i => (T i).val) ≤ sin (radius k) := by
  let f := complementaryFrame h hd
  let p := fun i : Fin k => midpointNode 0 (radius k) i.val
  choose T hT hV hu using fun i => hA (direction f (p i)) (direction_mem f _).2
  refine ⟨fun i => ⟨T i,hT i⟩,hV,worst_from_circle h f hV (sin_radius_pos hk).le ?_⟩
  intro t ht
  obtain ⟨i,hi⟩ := direction_mesh hk ht
  refine ⟨i,?_⟩
  rw [loss_incident f (hu i)]
  exact (mul_le_of_le_one_right (abs_nonneg _) ((loss_le_norm _ _).trans_eq
    (tangent_unit f _))).trans hi

theorem width_upper (h : V ≤ W) (hd : finrank ℝ V + 2 = finrank ℝ W)
    (hA : extendsThrough V W A) (hk : 0 < k) :
    width W A k ≤ sin (radius k) := by
  obtain ⟨T,_,hT⟩ := equal_list h hd hA hk
  exact (width_le_worst W T).trans hT

/-- Both inequalities of (1) with strict separation at each positive
finite budget. In the upper bound only the exhibited subfamily is used. -/
theorem two_dimensional (h : V ≤ W) (hd : finrank ℝ V + 2 = finrank ℝ W)
    (hA : extendsThrough V W A) (hδ : 0 < width W A 1) (hk : 0 < k) :
    adaptive W A = 0 ∧ 0 < width W A k ∧
      width W A 1 * sin (radius k) ≤ width W A k ∧ width W A k ≤ sin (radius k) :=
  ⟨adaptive_through hA,width_pos (family_exists hA) hk hδ,
    width_lower (family_exists hA) hk W,width_upper h hd hA hk⟩

end
end StructureCompetition.SharedReadout
