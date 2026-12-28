module

public import StructureCompetition.CubicMenus.Flatten

@[expose] public section

namespace StructureCompetition.CubicMenus

variable {n p : ℕ} {x : Fin n → ℝ} {b t : ℝ}

/-- F_p(u,w) in CUBIC-MENUS §2, using u as the number of excess slots. -/
noncomputable def signCost (b t w : ℝ) (p u : ℕ) : ℝ :=
  ((p+u:ℕ):ℝ) * (b + w*(u:ℝ)^(-(1/t)))^t

/-- The constant level on a block with u excess slots. -/
noncomputable def level (b t w : ℝ) (u : ℕ) : ℝ := b + w*(u:ℝ)^(-(1/t))

variable {u : ℕ} {w s : ℝ}

lemma level_gt (hw : 0 < w) (hu : 0 < u) : b < level b t w u := by
  unfold level
  exact lt_add_of_pos_right _ (by positivity)

lemma cost_nonneg (hb : 0 ≤ b) (hw : 0 < w) (hu : 0 < u) (p : ℕ) :
    0 ≤ signCost b t w p u :=
  mul_nonneg (by positivity) (Real.rpow_nonneg (hb.trans (level_gt hw hu).le) _)

lemma tail_at_level (ht : 0 < t) (hw : 0 < w) (hu : 0 < u) (b : ℝ) :
    (u:ℝ)*max (level b t w u-b) 0 ^ t = w^t := by
  have hu' : 0 < (u:ℝ) := by exact_mod_cast hu
  rw [max_eq_left (sub_nonneg.mpr (level_gt hw hu).le),level,add_sub_cancel_left,
    Real.mul_rpow hw.le (by positivity),← Real.rpow_mul hu'.le,neg_mul,
    one_div_mul_cancel ht.ne',Real.rpow_neg_one,mul_left_comm,mul_inv_cancel₀ hu'.ne',mul_one]

/-- The sign cost is the *least* total mass of a fixed flat block
that incurs the requested error. -/
theorem signCost_le_iff (hb : 0 ≤ b) (ht : 0 < t) (hw : 0 < w) (hu : 0 < u)
    (hs : 0 ≤ s) (p : ℕ) :
    signCost b t w p u ≤ s ↔ w^t ≤ (u:ℝ)*excessMass b t (s / ((p+u:ℕ):ℝ)) := by
  have hu' : 0 < (u:ℝ) := by positivity
  have hk : 0 < ((p+u:ℕ):ℝ) := by positivity
  have hl : b < level b t w u := level_gt hw hu
  let r := (s / ((p+u:ℕ):ℝ))^(1/t)
  have hr : 0 ≤ r := by unfold r; positivity
  have hrt : r^t = s / ((p+u:ℕ):ℝ) := by
    unfold r
    rw [one_div,Real.rpow_inv_rpow (by positivity) ht.ne']
  change ((p+u:ℕ):ℝ) * (level b t w u)^t ≤ s ↔ w^t ≤ (u:ℝ)*max (r-b) 0 ^ t
  rw [mul_comm,← le_div_iff₀ hk,← hrt, Real.rpow_le_rpow_iff (hb.trans hl.le) hr ht,
    ← tail_at_level ht hw hu b, mul_le_mul_iff_right₀ hu',
    Real.rpow_le_rpow_iff (le_max_right _ _) (le_max_right _ _) ht,
    max_eq_left (sub_nonneg.mpr hl.le),le_max_iff]
  constructor
  · intro h
    exact Or.inl (by linarith)
  · rintro (h|h) <;> linarith

lemma positive_mass_of_tail (hb : 0 ≤ b) (ht : 0 < t)
    (h0 : ∀ i, 0 ≤ x i) (he : 0 < tailEnergy b t p x) : 0 < ∑ i, x i := by
  by_contra! hn
  have hz (i : Fin n) : x i = 0 :=
    le_antisymm ((Finset.single_le_sum (f := x) (fun j _ => h0 j)
      (Finset.mem_univ i)).trans hn) (h0 i)
  simp [tailEnergy,hz,excessMass_zero hb ht] at he

/-- Extraction with an explicit support witness at position p+u.
In particular two opposite signs extracted from one spectrum cannot
run past each other. -/
theorem signCost_of_tail (hb : 0 ≤ b) (ht : 1 ≤ t) (hw : 0 < w)
    (hx : Antitone x) (h0 : ∀ i, 0 ≤ x i) (he : w^t ≤ tailEnergy b t p x) :
    ∃ u : ℕ, 0 < u ∧ ∃ k : Fin n, p+u = k.val+1 ∧ 0 < x k ∧
      signCost b t w p u ≤ ∑ i, x i := by
  have ht' : 0 < t := by linarith
  have hp := Real.rpow_pos_of_pos hw t
  have hs := positive_mass_of_tail hb ht' h0 (hp.trans_le he)
  obtain ⟨k,hk,hg⟩ := flatten_tail hb ht hx h0 hs p
  have hu : p < k.val + 1 := by
    by_contra! hc
    rw [Nat.sub_eq_zero_of_le hc,Nat.cast_zero,zero_mul] at hg
    exact hp.not_ge (he.trans hg)
  let u := k.val+1-p
  have hpu : p+u = k.val+1 := by unfold u; omega
  have hu' : 0 < u := by unfold u; omega
  refine ⟨u,hu',k,hpu,hk,(signCost_le_iff hb ht' hw hu' hs.le p).mpr ?_⟩
  rw [hpu,Nat.cast_add,Nat.cast_one]
  exact he.trans hg

end StructureCompetition.CubicMenus
