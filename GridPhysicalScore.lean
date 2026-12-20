module
public import RealGram
@[expose] public section

/-! Each certified strip is outside D and E. Its verified orientation
and threshold place it in the literal W set or one of the sign-lock
cones; the orientation is never counted twice. -/
open MeasureTheory Real Set
noncomputable section
namespace MAIS.CoinLine.Mixed.Geometry.Grid
variable {i k d : ℕ} {q : Row} {b : Bool}

theorem signed_band {r : ℝ} (hk : k ≤ 128) (hr : r ∈ band b k) :
    0 < Triangle.y b * r ∧ level k ^ 2 < r^2 ∧ r^2 < 1 := by
  have hn := (level_bounds hk).1
  cases b
  · change -1 < r ∧ r < -level k at hr
    have hh : 0 < -r := by linarith
    simp only [Triangle.y,Bool.false_eq_true,if_false,neg_mul,one_mul]
    exact ⟨hh,by nlinarith [hr.2],by nlinarith [hr.1]⟩
  · change level k < r ∧ r < 1 at hr
    have hh := hn.trans_lt hr.1
    simp only [Triangle.y,if_true,one_mul]
    exact ⟨hh,by nlinarith [hr.1],by nlinarith [hr.2]⟩

theorem band_values (hk : k ≤ 128) (hn : 0 < norm₂ q.2)
    (hr : q.1 / norm₂ q.2 ∈ band (positive i) k) :
    0 < Triangle.y (positive i) * q.1 ∧
       level k ^ 2 * norm₂ q.2 ^ 2 < q.1^2 ∧ q.1^2 < norm₂ q.2 ^ 2 := by
  have h := signed_band hk hr
  rwa [←mul_div_assoc,div_pos_iff_of_pos_right hn,div_pow,lt_div_iff₀ (by positivity),
    div_lt_iff₀ (by positivity),one_mul] at h

theorem tilt_lower (hp : 0 < tmin i) (hx : unitPiece i q.2) :
    (tmin i:ℝ) ≤ tilt (Triangle.y (positive i)) q.2 := by
  obtain ⟨hl,hh⟩ := unit_bounds hx
  have ha : coord (bound i 0).y ≤ q.2.2.1 := hl.2.1
  have hb : coord (bound i 0).z ≤ q.2.2.2 := hl.2.2
  have hc : q.2.2.1 ≤ coord (bound i 2).y := hh.2.1
  have hd : q.2.2.2 ≤ coord (bound i 2).z := hh.2.2
  unfold coord at ha hb hc hd
  by_cases h : positive i
  · simp only [tmin,h,if_true,Triangle.y,tilt] at hp ⊢
    rw [Nat.cast_sub (by omega)]
    linarith
  · simp only [tmin,h,Bool.false_eq_true,if_false,Triangle.y,tilt] at hp ⊢
    rw [Nat.cast_sub (by omega)]
    linarith

theorem guardC (hc : goodC i k = true) (hk : k ≤ 128) (hx : unitPiece i q.2)
    (ha : 0 < Triangle.y (positive i) * q.1)
    (hb : level k ^ 2 * norm₂ q.2 ^ 2 < q.1^2)
    (hu : q.1^2 < norm₂ q.2 ^ 2) : lock q (Triangle.y (positive i)) := by
  simp only [goodC,Bool.and_eq_true,decide_eq_true_eq] at hc
  have hp : 0 < tmin i := by
    by_contra! he
    have h := hc.1
    rw [Nat.eq_zero_of_le_zero he] at h
    simp [upper] at h
  have hpos : 0 < (tmin i:ℝ) := by exact_mod_cast hp
  have ht := tilt_lower hp hx
  have hs := pow_le_pow_left₀ hpos.le ht 2
  have hn := (unit_norm hx).2
  have h₁ : (upper i:ℝ) ≤ 81 * (tmin i:ℝ)^2 := by exact_mod_cast hc.1
  have h₂ : 8*(upper i:ℝ)*16384 ≤
      8*(upper i:ℝ)*((128-k:ℕ):ℝ)^2 + 16384*(tmin i:ℝ)^2 := by exact_mod_cast hc.2
  have he : 8*(1-level k ^2) * upper i ≤ (tmin i:ℝ)^2 := by
    unfold level
    linarith only [h₂]
  have hnn := level_bounds hk
  have hne : 0 ≤ 8*(1-level k ^2) := by nlinarith [hnn.1,hnn.2]
  refine ⟨by cases positive i <;> simp [Triangle.y],ha,hpos.trans_le ht,
    by linarith only [hs,h₁,hn],?_,?_⟩
  · linarith only [hu,sq_nonneg (tilt (Triangle.y (positive i)) q.2)]
  · linarith only [hs,he,hb,mul_le_mul_of_nonneg_left hn hne]

theorem normalized (ha : awake i = true) (hk : k ≤ 128) (hx : unitPiece i q.2)
    (hr : q.1 / norm₂ q.2 ∈ band (positive i) k)
    (h : goodW i k = true ∨ goodC i k = true) :
    q ∈ supplement ∧ q ∉ baseline 4 := by
  have hl := not_off ha hx
  have hn := norm2_pos (live_nonzero (show q.2 ∉ inactive 4 from hl))
  obtain ⟨hs,hd,hu⟩ := band_values hk hn hr
  constructor
  · rcases h with hw|hc
    · have hg := guardW hw
      have hy : -Triangle.y (!positive i) = Triangle.y (positive i) := by
        cases positive i <;> simp [Triangle.y]
      have ht : target i k < q.1^2 :=
        (mul_le_mul_of_nonneg_left (unit_norm hx).1 (sq_nonneg (level k))).trans_lt hd
      refine Or.inl ⟨Triangle.y (!positive i),Triangle.certified_pure (unit_bounds hx).2 hl
        (by rwa [hy]) ht ?_ hg.2⟩
      simpa using hg.1
    · exact Or.inr ⟨_,guardC hc hk hx hs hd hu⟩
  · rintro (ho|⟨_,hb⟩)
    · exact hl ho
    linarith only [hu,hb,sq_nonneg q.1]

theorem included (h : valid i k d b = true)
    (hx : q ∈ ratios (piece i) (band (positive i) k)) : q ∈ supplement ∧ q ∉ baseline 4 := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨_,hk⟩,_⟩,ha⟩,hg⟩ := h
  obtain ⟨t,ht,hm⟩ := rescaled hx.1
  have hr : (t • q).1 / norm₂ (t • q).2 ∈ band (positive i) k := by
    rw [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,norm2_smul ht.le,mul_div_mul_left _ _ ht.ne']
    exact hx.2
  have hw : goodW i k = true ∨ goodC i k = true := by
    split at hg
    · exact Or.inl hg
    · exact Or.inr hg
  obtain ⟨hs,he⟩ := normalized ha hk (q := t • q) hm hr hw
  refine ⟨supplement_down ht hs,fun hb => he ?_⟩
  rcases hb with ho|⟨hn,hb⟩
  · exact Or.inl ((inactive_cone 4 t ht q.2).mpr ho)
  · apply Or.inr
    simp only [dominant,mem_setOf_eq,Prod.smul_fst,smul_eq_mul,Prod.smul_snd,
      norm2_smul ht.le,mul_pow]
    exact ⟨mul_ne_zero ht.ne' hn,by linarith only [mul_le_mul_of_nonneg_left hb (sq_nonneg t)]⟩

#print axioms included
end MAIS.CoinLine.Mixed.Geometry.Grid
