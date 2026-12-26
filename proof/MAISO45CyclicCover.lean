module

public import MAISO45
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Data.Finset.Max

@[expose] public section

/-!
# O45: a finite cyclic cover of the activation plane

The cyclic successor minimizes the positive angular displacement to a
different dictionary atom. An input belongs to the outgoing sector of a
dictionary atom minimizing the displacement to that input.
-/

namespace MAIS.O45CyclicCover

open MAIS.O45 Set

noncomputable section

def asComplex (h : Plane) : ℂ := ⟨h.1, h.2⟩

def angle (h : Plane) : ℝ := Complex.arg (asComplex h)

abbrev turn : ℝ := 2 * Real.pi

/-- Forward difference in one turn, using arguments in (-π, π]. -/
def forward (a b : ℝ) : ℝ := if a ≤ b then b - a else b - a + turn

private theorem angle_mem (h : Plane) : angle h ∈ Ioc (-Real.pi) Real.pi :=
  ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩

private theorem forward_range {a b : ℝ} (ha : a ∈ Ioc (-Real.pi) Real.pi)
    (hb : b ∈ Ioc (-Real.pi) Real.pi) : 0 ≤ forward a b ∧ forward a b < turn := by
  unfold forward
  split_ifs with h
  · constructor <;> linarith [ha.1, hb.2]
  · constructor <;> linarith [ha.2, hb.1]

private theorem forward_pos {a b : ℝ} (ha : a ∈ Ioc (-Real.pi) Real.pi)
    (hb : b ∈ Ioc (-Real.pi) Real.pi) (hne : a ≠ b) : 0 < forward a b := by
  unfold forward
  split_ifs with h
  · exact sub_pos.mpr (lt_of_le_of_ne h hne)
  · linarith [ha.2, hb.1]

/-- When the forward positions from a base are ordered, subtract them to
obtain their own forward displacement. -/
theorem forward_sub_of_le {a b c : ℝ} (ha : a ∈ Ioc (-Real.pi) Real.pi)
    (hb : b ∈ Ioc (-Real.pi) Real.pi) (hc : c ∈ Ioc (-Real.pi) Real.pi)
    (h : forward a b ≤ forward a c) :
    forward b c = forward a c - forward a b := by
  have h₁ := ha.1
  have h₂ := ha.2
  have h₃ := hb.1
  have h₄ := hb.2
  have h₅ := hc.1
  have h₆ := hc.2
  unfold forward at *
  split_ifs at * <;> linarith [Real.pi_pos]

private theorem norm_asComplex_unit {u : Plane} (hu : unit u) : ‖asComplex u‖ = 1 := by
  have hsq : ‖asComplex u‖ ^ 2 = 1 := by
    rw [Complex.sq_norm]
    exact hu
  nlinarith [norm_nonneg (asComplex u)]

private theorem angle_inj_on_unit {u v : Plane} (hu : unit u) (hv : unit v)
    (h : angle u = angle v) : u = v := by
  have hur := Complex.norm_mul_cos_arg (asComplex u)
  have hui := Complex.norm_mul_sin_arg (asComplex u)
  have hvr := Complex.norm_mul_cos_arg (asComplex v)
  have hvi := Complex.norm_mul_sin_arg (asComplex v)
  rw [norm_asComplex_unit hu, one_mul] at hur hui
  rw [norm_asComplex_unit hv, one_mul] at hvr hvi
  change Real.cos (angle u) = u.1 at hur
  change Real.sin (angle u) = u.2 at hui
  change Real.cos (angle v) = v.1 at hvr
  change Real.sin (angle v) = v.2 at hvi
  rw [h] at hur hui
  exact Prod.ext (hur.symm.trans hvr) (hui.symm.trans hvi)

private theorem sin_forward (a b : ℝ) : Real.sin (forward a b) = Real.sin (b - a) := by
  unfold forward
  split_ifs
  · rfl
  · exact Real.sin_add_two_pi _

private theorem sin_forward_sub (a b c : ℝ) :
    Real.sin (forward a c - forward a b) = Real.sin (c - b) := by
  by_cases hb : a ≤ b <;> by_cases hc : a ≤ c
  · simp [forward, hb, hc, show c - a - (b - a) = c - b by ring]
  · rw [forward, ite_eq_right hc, forward, ite_eq_left hb,
      show c - a + turn - (b - a) = c - b + turn by ring, Real.sin_add_two_pi]
  · rw [forward, ite_eq_left hc, forward, ite_eq_right hb,
      show c - a - (b - a + turn) = c - b - turn by ring, Real.sin_sub_two_pi]
  · simp [forward, hb, hc, show c - a + turn - (b - a + turn) = c - b by ring]

private theorem cross_eq_sin (u v : Plane) :
    cross u v = ‖asComplex u‖ * ‖asComplex v‖ * Real.sin (angle v - angle u) := by
  have hur : ‖asComplex u‖ * Real.cos (angle u) = u.1 :=
    Complex.norm_mul_cos_arg (asComplex u)
  have hui : ‖asComplex u‖ * Real.sin (angle u) = u.2 :=
    Complex.norm_mul_sin_arg (asComplex u)
  have hvr : ‖asComplex v‖ * Real.cos (angle v) = v.1 :=
    Complex.norm_mul_cos_arg (asComplex v)
  have hvi : ‖asComplex v‖ * Real.sin (angle v) = v.2 :=
    Complex.norm_mul_sin_arg (asComplex v)
  rw [Real.sin_sub]
  unfold cross
  rw [← hur, ← hui, ← hvr, ← hvi]
  ring

private theorem sin_nonpos_upper_half {x : ℝ} (hlo : Real.pi ≤ x) (hhi : x ≤ turn) :
    Real.sin x ≤ 0 := by
  rw [← Real.sin_sub_two_pi]
  exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (sub_nonpos.mpr hhi) (by linarith)

private theorem sin_neg_upper_half {x : ℝ} (hlo : Real.pi < x) (hhi : x < turn) :
    Real.sin x < 0 := by
  rw [← Real.sin_sub_two_pi]
  exact Real.sin_neg_of_neg_of_neg_pi_lt (sub_neg.mpr hhi) (by linarith)

/-- Comparison of angular displacements gives membership in the paper's
half-plane definition, including antipodal and major sectors. -/
theorem inSector_of_forward_le {u v h : Plane} (hu : unit u) (hv : unit v)
    (hangle : forward (angle u) (angle h) ≤ forward (angle u) (angle v)) :
    inSector u v h := by
  let g := forward (angle u) (angle v)
  let t := forward (angle u) (angle h)
  have ht : 0 ≤ t := (forward_range (angle_mem u) (angle_mem h)).1
  have htg : t ≤ g := hangle
  have hcross : cross u v = Real.sin g := by
    rw [cross_eq_sin, norm_asComplex_unit hu, norm_asComplex_unit hv]
    simp [g, sin_forward]
  have hleft : cross u h = ‖asComplex h‖ * Real.sin t := by
    rw [cross_eq_sin, norm_asComplex_unit hu]
    simp [t, sin_forward]
  have hright : cross h v = ‖asComplex h‖ * Real.sin (g - t) := by
    rw [cross_eq_sin, norm_asComplex_unit hv]
    simp [g, t, sin_forward_sub]
  unfold inSector
  by_cases hg : g ≤ Real.pi
  · have hs : 0 ≤ cross u v := by
      rw [hcross]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (ht.trans htg) hg
    rw [ite_eq_left hs, hleft, hright]
    exact ⟨mul_nonneg (norm_nonneg _) (Real.sin_nonneg_of_nonneg_of_le_pi ht (htg.trans hg)),
      mul_nonneg (norm_nonneg _) (Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr htg)
        (by linarith))⟩
  · have hs : ¬ 0 ≤ cross u v := by
      rw [hcross]
      exact (sin_neg_upper_half (lt_of_not_ge hg) (forward_range (angle_mem u) (angle_mem v)).2).not_ge
    rw [ite_eq_right hs, hleft, hright]
    by_cases htp : t ≤ Real.pi
    · exact Or.inl (mul_nonneg (norm_nonneg _) (Real.sin_nonneg_of_nonneg_of_le_pi ht htp))
    · exact Or.inr (mul_nonneg (norm_nonneg _) (Real.sin_nonneg_of_nonneg_of_le_pi
        (sub_nonneg.mpr htg) (by linarith [(forward_range (angle_mem u) (angle_mem v)).2])))

/-- Every unit direction at or beyond the outgoing endpoint is outside the
open sector. The starting ray itself is also outside the open sector. -/
theorem outsideSector_of_forward_ge {u v w : Plane} (hu : unit u) (hv : unit v)
    (hw : unit w)
    (hangle : w = u ∨ forward (angle u) (angle v) ≤ forward (angle u) (angle w)) :
    outsideSector u v w := by
  let g := forward (angle u) (angle v)
  let t := forward (angle u) (angle w)
  have hg0 : 0 ≤ g := (forward_range (angle_mem u) (angle_mem v)).1
  have hgTurn : g < turn := (forward_range (angle_mem u) (angle_mem v)).2
  have htTurn : t < turn := (forward_range (angle_mem u) (angle_mem w)).2
  have hcross : cross u v = Real.sin g := by
    rw [cross_eq_sin, norm_asComplex_unit hu, norm_asComplex_unit hv]
    simp [g, sin_forward]
  have hleft : cross u w = Real.sin t := by
    rw [cross_eq_sin, norm_asComplex_unit hu, norm_asComplex_unit hw]
    simp [t, sin_forward]
  have hright : cross w v = Real.sin (g - t) := by
    rw [cross_eq_sin, norm_asComplex_unit hw, norm_asComplex_unit hv]
    simp [g, t, sin_forward_sub]
  unfold outsideSector
  by_cases hg : g ≤ Real.pi
  · have hs : 0 ≤ cross u v := hcross ▸ Real.sin_nonneg_of_nonneg_of_le_pi hg0 hg
    rw [ite_eq_left hs]
    rcases hangle with rfl | hangle
    · left
      simp [cross, mul_comm]
    · rw [hleft, hright]
      have hgt : g ≤ t := hangle
      by_cases htp : Real.pi ≤ t
      · exact Or.inl (sin_nonpos_upper_half htp htTurn.le)
      · exact Or.inr (Real.sin_nonpos_of_nonpos_of_neg_pi_le (sub_nonpos.mpr hgt) (by linarith))
  · have hs : ¬ 0 ≤ cross u v := hcross ▸ (sin_neg_upper_half (lt_of_not_ge hg) hgTurn).not_ge
    rw [ite_eq_right hs]
    rcases hangle with rfl | hangle
    · exact ⟨by simp [cross, mul_comm], le_of_not_ge hs⟩
    · rw [hleft, hright]
      have hgt : g ≤ t := hangle
      exact ⟨sin_nonpos_upper_half ((le_of_lt (lt_of_not_ge hg)).trans hgt) htTurn.le,
        Real.sin_nonpos_of_nonpos_of_neg_pi_le (sub_nonpos.mpr hgt) (by linarith)⟩

/-- A finite dictionary of at least two distinct unit directions has a cyclic
successor whose closed outgoing sectors cover every input. No dictionary
direction is strictly inside any of the outgoing sectors. -/
theorem finite_unit_dictionary_cyclic_cover {ι : Type*} [Fintype ι]
    (D : ι → Plane) (hD : ∀ i, unit (D i)) (hInj : Function.Injective D)
    (hd : 2 ≤ Fintype.card ι) :
    ∃ next : ι → ι,
      (∀ i, D i ≠ D (next i)) ∧
      (∀ i k, outsideSector (D i) (D (next i)) (D k)) ∧
      (∀ h, ∃ i, inSector (D i) (D (next i)) h) := by
  classical
  let θ := fun i => angle (D i)
  let dist := fun i j => forward (θ i) (θ j)
  have hnonempty (i : ι) : (Finset.univ.erase i).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
    omega
  have hchoice (i : ι) : ∃ j, j ≠ i ∧ ∀ k, k ≠ i → dist i j ≤ dist i k := by
    obtain ⟨j, hj, hjmin⟩ := Finset.exists_min_image _ (dist i) (hnonempty i)
    exact ⟨j, (Finset.mem_erase.mp hj).1,
      fun k hk => hjmin k (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)⟩
  choose next hnext hleast using hchoice
  refine ⟨next, ?_, ?_, ?_⟩
  · intro i he
    exact hnext i (hInj he.symm)
  · intro i k
    apply outsideSector_of_forward_ge (hD i) (hD (next i)) (hD k)
    by_cases he : k = i
    · exact Or.inl (congrArg D he)
    · exact Or.inr (hleast i k he)
  · intro h
    let g := fun i => forward (θ i) (angle h)
    have hwhole : (Finset.univ : Finset ι).Nonempty := by
      apply Finset.card_pos.mp
      rw [Finset.card_univ]
      omega
    obtain ⟨i, _, hi⟩ := Finset.exists_min_image _ g hwhole
    refine ⟨i, inSector_of_forward_le (hD i) (hD (next i)) ?_⟩
    change g i ≤ dist i (next i)
    by_contra! hgap
    have hpos : 0 < dist i (next i) := by
      apply forward_pos (angle_mem (D i)) (angle_mem (D (next i)))
      intro he
      exact hnext i (hInj (angle_inj_on_unit (hD i) (hD (next i)) he).symm)
    have hstep : g (next i) = g i - dist i (next i) :=
      forward_sub_of_le (angle_mem (D i)) (angle_mem (D (next i))) (angle_mem h) hgap.le
    linarith only [hi (next i) (Finset.mem_univ _), hstep, hpos]

end

#print axioms MAIS.O45CyclicCover.forward_sub_of_le
#print axioms MAIS.O45CyclicCover.inSector_of_forward_le
#print axioms MAIS.O45CyclicCover.outsideSector_of_forward_ge
#print axioms MAIS.O45CyclicCover.finite_unit_dictionary_cyclic_cover

end MAIS.O45CyclicCover
