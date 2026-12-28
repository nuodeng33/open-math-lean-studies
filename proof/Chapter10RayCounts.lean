module

public import Chapter10AllSpeeds
public import Chapter10VelocityReduction
public import Chapter10FiveOrder

/-! The fixed direction in cubic slot four separates the ten radial
speeds. The comparison uses a maximizing coordinate of the actual sup
norm and eliminates the sign by squaring. -/
@[expose] public section
namespace StructureCompetition.Physical45.Radial.FiveReduction
open Marks45 Transition45
noncomputable section

open Filter Topology

theorem five_labels (z : StrictPhysicalFiber) :
    ∃ (j : Fin 10) (b c : K), pairLabel b c j ∧
      FRed (minus z.val) b ∧ FRed (plus z.val) c ∧
      ∀ i, FRed ((actualVelocity ray z).1 i) (pairValues j i) := by
  have h : Incidence z.val fiveTarget :=
    (incidence_iff z.val fiveTarget).mpr ⟨z.property.1.distinct, z.property.2⟩
  obtain ⟨k,hk⟩ := real_pivot_exists
  let p := minus z.val
  let q := plus z.val
  have hl : p < q := position_order h.roots
  have hp : marks5 p = 0 :=
    (h.five_position ((position_roots h.roots.le).mpr (Or.inr rfl))).1
  have hq : marks5 q = 0 :=
    (h.five_position ((position_roots h.roots.le).mpr (Or.inl rfl))).1
  have hr := pair_positions (k := k) hl
  have hi := pair_incidence hk hl hp hq
  have he := h.five_identified hi hr.1.symm hr.2.symm
  obtain ⟨a, ha, b, hb, c, hc, hn, ak, bp, cq⟩ := all_modular_triples hk hp hq hl.ne
  obtain ⟨j, hj, test⟩ := all_velocity_tests a b c ha hb hc hn
  refine ⟨j,b,c,hj,bp,cq,?_⟩
  have hchart : chart (pointFive z) = z.val := chart_unchart h.roots
  have hpt : ordered (chart (pointFive z)) = markRecord k p q := by
    rw [hchart, he]
    exact ordered_forget (d := markRecord k p q) hl
  have hz : slice (pointFive z) = nil fiveTarget := by
    change model 0 (chart (pointFive z)) = _
    rw [hchart]
    exact z.property.2.2
  obtain ⟨x,hx,hv⟩ := velocity_equations (pointFive z) (actualVelocity ray z) ray
    (unchart_pos h.roots) ((unchart_shape h.roots).trans z.property.2.1) hz
    ((velocity_iff ray z _).mpr rfl)
  rw [hpt] at hx hv
  exact reduced_velocity hl hn ak bp cq (unordered_finite_gate a ha b hb c hc hn) hx hv test

private theorem same_pair {b c b' c' : K} {i : Fin 10}
    (h : pairLabel b c i) (h' : pairLabel b' c' i) :
    (b = b' ∧ c = c') ∨ (b = c' ∧ c = b') := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    rcases h' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp

private theorem same_mark {x y : ℝ} {a b : K}
    (hx : marks5 x = 0) (hy : marks5 y = 0) (hu : FRed x a) (hv : FRed y b)
    (eq : a = b) : x = y := by
  by_contra hn
  exact marked_pair_stays_distinct hx hy hn hu hv (congrArg embed eq)

private theorem norm_entry (x : Shape) : ∃ i, ‖x‖ = |x i| := by
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun j => ‖x j‖)
    (Finset.univ_nonempty)
  refine ⟨i, ?_⟩
  rw [← Real.norm_eq_abs]
  apply le_antisymm _ (norm_le_pi_norm x i)
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr (fun j => hi j (Finset.mem_univ _))

theorem ray_positive (z : StrictPhysicalFiber) : 0 < actualSpeed ray z := by
  obtain ⟨j, b, c, _, _, _, hz⟩ := five_labels z
  exact (norm_pos_iff.mpr ((hz 0).real_ne_zero (value_nonzero j 0))).trans_le
    (norm_le_pi_norm (actualVelocity ray z).1 0)

theorem ray_injective : Function.Injective (actualSpeed ray) := by
  intro z z' h
  obtain ⟨i, hi⟩ := norm_entry (actualVelocity ray z).1
  obtain ⟨i', hi'⟩ := norm_entry (actualVelocity ray z').1
  obtain ⟨j,b,c,hj,hb,hc,rz⟩ := five_labels z
  obtain ⟨j',b',c',hj',hb',hc',rz'⟩ := five_labels z'
  have hs := congrArg (fun t : ℝ => t^2) (hi.symm.trans (h.trans hi'))
  simp only [sq_abs] at hs
  have e := (rz i).pow 2
  rw [hs] at e
  have ej := congrArg pairIndex (e.unique ((rz' i').pow 2))
  rw [value_key, value_key] at ej
  subst j'
  have h₁ := (incidence_iff z.val fiveTarget).mpr ⟨z.property.1.distinct,z.property.2⟩
  have h₂ := (incidence_iff z'.val fiveTarget).mpr ⟨z'.property.1.distinct,z'.property.2⟩
  have p := (h₁.five_position ((position_roots h₁.roots.le).mpr (Or.inr rfl))).1
  have q := (h₁.five_position ((position_roots h₁.roots.le).mpr (Or.inl rfl))).1
  have p' := (h₂.five_position ((position_roots h₂.roots.le).mpr (Or.inr rfl))).1
  have q' := (h₂.five_position ((position_roots h₂.roots.le).mpr (Or.inl rfl))).1
  rcases same_pair hj hj' with ⟨m,n⟩|⟨m,n⟩
  · exact Subtype.ext (h₁.five_identified h₂ (same_mark p p' hb hb' m)
      (same_mark q q' hc hc' n))
  · have hlt := position_order h₁.roots
    rw [same_mark p q' hb hc' m, same_mark q p' hc hb' n] at hlt
    exact False.elim ((position_order h₂.roots).not_ge hlt.le)

theorem simultaneous_motion :
    ∃ e : Fin 10 ≃ StrictPhysicalFiber, Centre fiveTarget (pointFive ∘ e) ∧
      Motion (pointFive ∘ e) ray (actualVelocity ray ∘ e) :=
  (simultaneous_order ray).mpr ⟨ray_last, ray_positive, ray_injective⟩

/-- All eleven inner counts with outer count ten, on a common ray and
with the same nested boxes at every prescribed positive target radius. -/
theorem eleven_counts_on_ray (y : Center) :
    ∃ b η L : ℝ, 0 < b ∧ 0 < η ∧ η < L ∧ ∀ ρ > (0 : ℝ),
      ∀ᶠ a in 𝓝[>] (0:ℝ), ∃ t : Fin 11 → ℝ, (∀ m, 0 < t m ∧ t m < ρ) ∧
        Counts y a b η L (fun m => fiveTarget + t m • ray) := by
  obtain ⟨_, hc, hm⟩ := simultaneous_motion
  exact ten_to_eleven hc hm y

#print axioms ray_positive
#print axioms ray_injective
#print axioms simultaneous_motion
#print axioms eleven_counts_on_ray
end
end StructureCompetition.Physical45.Radial.FiveReduction
