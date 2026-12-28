import OrbitWitness

open StructureCompetition SupportChoice Set Filter Topology Module
open scoped InnerProductSpace ComplexConjugate
noncomputable section
namespace OrbitBudget
variable {I G J : Type} [Fintype I] [Fintype G] [Fintype J]

variable (u : G → V I)

def spec (J : Type) [Fintype J] (g : G) := panel J (u g)
def cost (J : Type) [Fintype J] (j : ℕ) := W (rows (spec u J)) (sphereK I J) j
def gap (I : Type) [Fintype I] := Real.sqrt (1 - 1 / (Fintype.card I : ℝ))
def missGap (I J : Type) [Fintype I] [Fintype J] :=
  Real.sqrt (1 - (1 - 1 / (Fintype.card J : ℝ)) / (Fintype.card I : ℝ))

variable [Nonempty I] [Nonempty J] [Nonempty G]

omit [Nonempty I] [Nonempty J] in
theorem compactK : IsCompact (sphereK I J) := isCompact_sphere 0 1

omit [Fintype G] [Nonempty G] [Nonempty J] in
theorem panel_err (hu : ∀ h i, ‖u h i‖ = 1) (g : G) {x : Batch I J} (hx : x ∈ sphereK I J) :
    strategyErr (rows (spec u J)) g x =
      Real.sqrt (1 - energy (u g) x / (Fintype.card I : ℝ)) := by
  rw [strategyErr_eq_infDist_S]
  have hx' := hx
  rw [sphereK, Metric.mem_sphere, dist_zero_right] at hx'
  rw [rows, spec, panel_error (hu g), hx', one_pow]

omit [Fintype G] in
theorem cost_lower (hu : ∀ h i, ‖u h i‖ = 1) {j : ℕ} (hj : 1 ≤ j) :
    gap I ≤ cost u J j := by
  classical
  obtain ⟨x,hx,he⟩ := uniform (J := J) u hu
  apply le_csInf (W_set_nonempty _ _ hj)
  rintro z ⟨T,hT,hjT,rfl⟩
  apply le_trans _ (menuPointErr_le_menuErr _ compactK T hT hx)
  apply Finset.le_inf'
  intro a _
  rw [panel_err u hu a hx, he a]
  exact le_rfl

variable [DecidableEq I]
theorem cost_full (hu : ∀ h i, ‖u h i‖ = 1) (ho : Ortho u)
    {j : ℕ} (hj : Fintype.card G ≤ j) : cost u J j = gap I := by
  obtain ⟨x,hx,-⟩ := uniform (J := J) u hu
  have hn : (sphereK I J).Nonempty := ⟨x,hx⟩
  have hs := Finset.univ_nonempty (α := G)
  refine le_antisymm ?_ (cost_lower u hu (le_trans (Fintype.card_pos) hj))
  refine (W_le_menuErr _ compactK hn _ hs hj).trans ?_
  refine (menuErr_le_iff _ hn _ hs _ compactK).mpr ?_
  intro y hy
  have hy' := hy
  rw [sphereK, Metric.mem_sphere, dist_zero_right] at hy'
  have he : ∑ g, energy (u g) y = ∑ _g : G, (1 : ℝ) := by
    rw [batch_energy u ho, hy']
    simp
  obtain ⟨g,hg,hi⟩ : ∃ g ∈ (Finset.univ : Finset G), 1 ≤ energy (u g) y := by
    by_contra! hgt
    exact (ne_of_lt (Finset.sum_lt_sum_of_nonempty hs hgt)) he
  apply (Finset.inf'_le (f := fun h => strategyErr (rows (spec u J)) h y) hg).trans
  rw [panel_err u hu g hy]
  exact Real.sqrt_le_sqrt (sub_le_sub_left (div_le_div_of_nonneg_right hi (by positivity)) 1)

theorem cost_missing (hu : ∀ h i, ‖u h i‖ = 1)
    {a b : J → I} (hab : ∀ k, a k ≠ b k) (hm : MixSum u a b)
    {j : ℕ} (hj : 1 ≤ j) (hsmall : j < Fintype.card G) :
    missGap I J ≤ cost u J j := by
  apply le_csInf (W_set_nonempty _ _ hj)
  rintro z ⟨T,hT,hjT,rfl⟩
  obtain ⟨g,hg⟩ : ∃ g : G, g ∉ T := by
    by_contra! h
    exact (not_lt.mpr ((Finset.card_le_card
      (show (Finset.univ : Finset G) ⊆ T from fun g _ => h g)).trans hjT)) hsmall
  obtain ⟨x,hx,he⟩ := missing u a b hu hab hm g
  apply le_trans _ (menuPointErr_le_menuErr _ compactK T hT hx)
  apply Finset.le_inf'
  intro h hh
  rw [panel_err u hu h hx, he h (by rintro rfl; contradiction)]
  exact le_rfl

omit [DecidableEq I] in
theorem gap_lt : gap I < missGap I J := by
  have hi : 1 ≤ (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
  apply Real.sqrt_lt_sqrt
  · exact sub_nonneg.mpr ((div_le_one (by positivity)).mpr hi)
  · exact sub_lt_sub_left (div_lt_div_of_pos_right
      (sub_lt_self (1 : ℝ) (by positivity)) (by positivity)) 1

end OrbitBudget
