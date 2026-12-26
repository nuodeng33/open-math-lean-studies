module

public import PolygonXC.Adaptive

/-! On a genuine arc the one-column error decreases to zero without ever reaching it. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace PolygonXC.Dictionary

variable {n j : ℕ} {t : Fin n → ℝ}

private theorem no_shared_ray {i k : Fin n} {u v : ℝ}
    (hu : t i ≤ u) (hv : v ≤ t k) (huv : u < v)
    (D : Dict n 1) (a b : Coef 1)
    (ha : readout D a = sweep t u) (hb : readout D b = sweep t v) : False := by
  have he : sweep t u i * sweep t v k = sweep t v i * sweep t u k := by
    rw [← ha, ← hb]
    simp only [readout,Fin.sum_univ_one]
    ring
  have hi := mass_pos (t i)
  have hk := mass_pos (t k)
  have h₀ := mass_pos u
  have h₁ := mass_pos v
  unfold sweep at he
  field_simp at he
  have hup := sub_nonneg.mpr hu
  have hvp := sub_nonneg.mpr hv
  have hlt : (u - t i)*(t k - v) < (v - t i)*(t k - u) :=
    mul_lt_mul_of_le_of_lt_of_nonneg_of_pos (by linarith) (by linarith) hvp (by linarith)
  have hsq := mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hlt.le hlt
    (mul_nonneg hup hvp) ((mul_nonneg hup hvp).trans_lt hlt)
  linarith only [he, hsq]

private theorem grid {a b : ℝ} (hab : a < b) (j : ℕ) :
    ∃ u : Fin (j+1) → ℝ, StrictMono u ∧ ∀ l, u l ∈ Set.Icc a b := by
  let d := (b-a)/((j:ℝ)+1)
  have hd : 0 < d := div_pos (sub_pos.mpr hab) (by positivity)
  refine ⟨fun l => a + l.val * d,?_,?_⟩
  · intro i k hik
    have h : (i.val : ℝ) < k.val := by exact_mod_cast (Fin.lt_def.mp hik)
    exact add_lt_add_right (mul_lt_mul_of_pos_right h hd) _
  intro l
  have hl : (l.val : ℝ) < (j:ℝ)+1 := by exact_mod_cast l.isLt
  have h : ((j:ℝ)+1)*d = b-a := mul_div_cancel₀ _ (by positivity)
  exact ⟨le_add_of_nonneg_right (mul_nonneg (by positivity) hd.le),
    by linarith only [mul_lt_mul_of_pos_right hl hd,h]⟩

theorem width_one_positive [NeZero n] (hn : 2 ≤ n) (ht : StrictMono t) (hj : 1 ≤ j) :
    0 < curveErr t 1 j := by
  let i : Fin n := ⟨0,by omega⟩
  let k : Fin n := ⟨n-1,by omega⟩
  have h₀ : mark t 0 = t i := by simp [mark,i]
  have h₁ : mark t n = t k := by simp [mark,k]
  obtain ⟨u,hu,hb⟩ := grid (ht (by show i < k; exact Fin.mk_lt_mk.mpr (by omega))) j
  let A : Fin n → Fin (j+1) → ℝ := fun p l => sweep t (u l) p
  have hin (l) : columns A l ∈ curve t :=
    ⟨u l, by rw [h₀,h₁]; exact hb l,rfl⟩
  apply lt_of_lt_of_le _ (finite_le_curve t A hin 1 hj)
  have hw : 0 ≤ menuValue A 1 j := by
    rw [menuValue_eq A _ hj]
    exact Metric.infDist_nonneg
  refine lt_of_le_of_ne hw ?_
  intro he
  obtain ⟨D,σ,a,ha⟩ := outputs_mem.mp ((menuValue_zero_iff A _ hj).mp he.symm)
  have hm (c d) (h : c < d) (hs : σ c = σ d) : False :=
    no_shared_ray (hb c).1 (hb d).2 (hu h) (D (σ d)) (a c) (a d)
      (hs ▸ ha c) (ha d)
  have hσ : Function.Injective σ := by
    intro c d e
    rcases lt_trichotomy c d with lt|eq|gt
    · exact False.elim (hm _ _ lt e)
    · exact eq
    · exact False.elim (hm _ _ gt e.symm)
  have hcard := Fintype.card_le_of_injective _ hσ
  simp at hcard

end PolygonXC.Dictionary
