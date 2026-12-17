module

public import MAISO2LowPlans

@[expose] public section

/-! Equality rigidity in the small-regret regime follows by
strictly shrinking the supporting box in the old width theorem. -/
open Set MeasureTheory Filter
open scoped BigOperators Classical Topology
namespace MAIS.O2.Scalar
noncomputable section
open MAIS.O2.Radius MAIS.O2.Sparse

variable {x y t a c δ B : ℝ}


variable {r : ℝ}

theorem tight_pos (hb : 0 < B) (hu : B < 1) (hd : 0 < δ) (hl : δ < cut B)
    (hxy : x < y) (hp : 0 ≤ x+y) (hfit : Fits x y δ) (hy : y < B) :
    y-x < width B δ := by
  have hδ : 0 < 1-δ := by linarith [cut_lt hb]
  let A := max y (2*δ/(1-δ))
  have hA : 0 < A := lt_of_lt_of_le (by positivity : 0 < 2*δ/(1-δ)) (le_max_right _ _)
  have hA' : A < B := max_lt hy ((div_lt_iff₀ hδ).mpr
    (by linarith only [(lt_div_iff₀ (by positivity : 0 < B+2)).mp hl]))
  have hcut : δ ≤ cut A := by
    rw [cut,le_div_iff₀ (by positivity : 0 < A+2)]
    linarith only [(div_le_iff₀ hδ).mp (show 2*δ/(1-δ) ≤ A from le_max_right _ _)]
  rw [width,if_pos hl.le]
  apply lt_of_le_of_lt (bound_low hA hd.le hcut hxy hp (le_max_left _ _) hfit)
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (by linarith) hd)
    (by positivity : 0 < (1+δ)^2)

theorem tight_width (hb : 0 < B) (hu : B < 1) (hd : 0 < δ) (hl : δ < cut B)
    (hxy : x < y) (hfit : Fits x y δ) (hx : -B ≤ x) (hy : y ≤ B) :
    y-x < width B δ ∨ (y-x = width B δ ∧ (x = -B ∨ y = B)) := by
  obtain h|h := (bound_width hb hd.le hxy hx hy hfit).lt_or_eq
  · exact Or.inl h
  refine Or.inr ⟨h,?_⟩
  rcases le_total 0 (x+y) with hp|hp
  · exact Or.inr (hy.eq_or_lt.resolve_right (fun hy' =>
      by linarith only [h,tight_pos hb hu hd hl hxy hp hfit hy']))
  · refine Or.inl (hx.eq_or_lt.resolve_right ?_).symm
    intro hx'
    have hi := tight_pos hb hu hd hl (neg_lt_neg hxy) (by linarith) (fits_reflect hfit)
      (by linarith)
    linarith

abbrev Patch := Bool ⊕ ↥(Icc (-1:ℝ) 1)

def zone (a r δ : ℝ) : Patch → Set ℝ
  | .inl true => Ioi (a-r*(1+δ))
  | .inl false => Iio (-a+r*(1+δ))
  | .inr z => Ioo (z.val-r) (z.val+r)

theorem zone_open (a r δ : ℝ) (j : Patch) : IsOpen (zone a r δ j) := by
  rcases j with b|z
  · cases b
    · exact isOpen_Iio
    · exact isOpen_Ioi
  · exact isOpen_Ioo

theorem zone_exists (hb : 0 < B) (hu : B < 1) (hd : 0 < δ) (hl : δ < cut B)
    (hr : 0 < r) (hB : B = a+r*(1+δ)) (hw : width B δ = 2*r)
    (π : Policy Trial) :
    ∃ j : Patch, ∀ u, (π,u) ∈ experiment (interval B) guess δ () →
      coord u ∈ zone a r δ j := by
  let T := fiber (experiment (interval B) guess δ) π ()
  by_cases he : T.Nonempty
  · have hc : IsCompact T := slice_compact
      (closed_experiment (interval_compact B) guess_continuous δ) π ()
    have hh : Continuous coord := (continuous_const.mul
      ((continuous_apply ()).comp continuous_subtype_val)).sub continuous_const
    obtain ⟨x,hx,hmin⟩ := hc.exists_isMinOn he hh.continuousOn
    obtain ⟨y,hy,hmax⟩ := hc.exists_isMaxOn he hh.continuousOn
    have hx' : coord x ∈ Icc (-B) B := hx.1
    have hy' : coord y ∈ Icc (-B) B := hy.1
    have hxy : coord x ≤ coord y := hmin hy
    have hpair : two x y ≤ fiber (experiment (interval B) guess δ) π := by
      rintro ⟨⟩ v hv
      rcases (show v=x ∨ v=y by simpa [two] using hv) with rfl|rfl
      · exact hx
      · exact hy
    have hf := (pair_iff hxy hd.le).mp
      ((compatible_iff guess (interval B) δ (two_small x y) (two_active x y)).mp ⟨π,hpair⟩).2
    by_cases h : coord y-coord x < width B δ
    · have h1 : (coord x+coord y)/2 ∈ Icc (-1:ℝ) 1 := by
        constructor <;> linarith [hx'.1,hy'.2]
      refine ⟨.inr ⟨_,h1⟩,?_⟩
      intro v hv
      have hu1 : coord x ≤ coord v := hmin hv
      have hu2 : coord v ≤ coord y := hmax hv
      change coord v ∈ Ioo ((coord x+coord y)/2-r) ((coord x+coord y)/2+r)
      constructor <;>linarith
    have hh' := (tight_width hb hu hd hl (show coord x < coord y by linarith) hf hx'.1 hy'.2).resolve_left h
    rcases hh'.2 with h1|h1
    · refine ⟨.inl false,?_⟩
      intro v hv
      change coord v < -a+r*(1+δ)
      linarith only [show coord v ≤ coord y from hmax hv,h1,hh'.1,hw,hB,mul_pos hr hd]
    · refine ⟨.inl true,?_⟩
      intro v hv
      change a-r*(1+δ) < coord v
      linarith only [show coord x ≤ coord v from hmin hv,h1,hh'.1,hw,hB,mul_pos hr hd]
  · exact ⟨.inl true,fun u hu => (he ⟨u,hu⟩).elim⟩

#print axioms tight_width
#print axioms zone_exists

def chamber (B δ a r : ℝ) (j : Patch) := {π : Policy Trial | ∀ y,
  (π,y) ∈ experiment (interval B) guess δ () → coord y ∈ zone a r δ j}

theorem chamber_open (B δ a r : ℝ) (j : Patch) : IsOpen (chamber B δ a r j) := by
  let U := experiment (interval B) guess δ () ∩
    {p : Policy Trial × Theta | coord p.2 ∉ zone a r δ j}
  have h1 : Continuous coord := (continuous_const.mul
    ((continuous_apply ()).comp continuous_subtype_val)).sub continuous_const
  have h2 : IsClosed U := (closed_experiment (interval_compact B) guess_continuous δ ()).inter
    ((zone_open a r δ j).isClosed_compl.preimage (h1.comp continuous_snd))
  have h3 : chamber B δ a r j = (Prod.fst '' U)ᶜ := by
    ext π
    simp only [chamber,mem_setOf,mem_compl_iff,mem_image]
    constructor
    · rintro h ⟨⟨π',y⟩,⟨hy,hz⟩,rfl⟩
      exact hz (h y hy)
    · intro h y hy
      by_contra hz
      exact h ⟨(π,y),⟨hy,hz⟩,rfl⟩
  rw [h3]
  exact (isClosedMap_fst_of_compactSpace _ h2).isOpen_compl

theorem coarse_tests (hb : 0 < B) (hu : B < 1) (hd : 0 < δ) (hl : δ < cut B)
    (hr : 0 < r) (hB : B = a+r*(1+δ)) (hw : width B δ = 2*r) :
    ∃ (s : Finset Trial) (d : Trial → ℝ), (∀ q ∈ s, 0 < d q) ∧
      ∀ z : Policy Trial, ∃ j : Patch, ∀ π, (∀ q ∈ s, dist (z q) (π q) < d q) →
        π ∈ chamber B δ a r j := by
  apply control (chamber_open B δ a r)
  intro π _
  exact mem_iUnion.mpr (zone_exists hb hu hd hl hr hB hw π)

#print axioms coarse_tests

end
end MAIS.O2.Scalar
