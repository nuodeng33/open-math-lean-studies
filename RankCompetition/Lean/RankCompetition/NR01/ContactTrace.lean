module

public import RankCompetition.NR01.ShadowQuotient

/-! Local restrictions on arbitrary real nonnegative factorizations of the
regular polygon slack matrix. The row test uses the supports and comparisons
between entries of one row. The two pressure tests below also track adjacent
entries of the factors. None of the tests requires a generic lift. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Real
open scoped Classical

namespace RankCompetition.NR01.ContactTrace

open RankCompetition.NR01.Odd Odd.Cubic

structure Data (n r : ℕ) where
  size : 3 ≤ n
  U : Fin n → Fin r → ℝ
  V : Fin n → Fin r → ℝ
  left : ∀ i k, 0 ≤ U i k
  right : ∀ j k, 0 ≤ V j k
  prod : ∀ i j, slack n i j = ∑ k, U i k * V j k

/-- The second factor is stored with its column index first. -/
theorem data_iff {n r : ℕ} (hn : 3 ≤ n) :
    Nonempty (Data n r) ↔ Factors (slack n) r := by
  constructor
  · rintro ⟨F⟩
    exact ⟨F.U,fun k j => F.V j k,F.left,fun k j => F.right j k,F.prod⟩
  rintro ⟨U,V,hu,hv,he⟩
  exact ⟨⟨hn,U,fun j k => V k j,hu,fun j k => hv k j,he⟩⟩

variable {n r : ℕ} [NeZero n] (F : Data n r) {i j a b : Fin n} {k l : Fin r}

def live (i j : Fin n) (k : Fin r) := 0 < F.U i k ∧ 0 < F.V j k

def privateAt (i : Fin n) (k : Fin r) (j : Fin n) :=
  live F i j k ∧ ∀ l, live F i j l → l = k

/-- The centered difference giving constant mass when applied to the
slack matrix. Its value on a single factor may have either sign. -/
def pressure (i : Fin n) (k : Fin r) :=
  F.U (i-1) k + F.U (i+1) k - 2*cos (2*theta n)*F.U i k

def mass (n : ℕ) := 2*cos (theta n)*(1-cos (2*theta n))

theorem sum_identity (i j : Fin n) :
    ∑ k, pressure F i k * F.V j k = mass n := by
  have he := trace_slack (i-1) j
  rw [sub_add_cancel] at he
  simp only [pressure,sub_mul,add_mul,mul_assoc,sum_sub_distrib,sum_add_distrib,
    ← mul_sum,← F.prod]
  simpa only [mass,mul_assoc] using he

omit [NeZero n] in
theorem below (i j : Fin n) (k : Fin r) :
    F.U i k * F.V j k ≤ slack n i j := by
  rw [F.prod]
  exact single_le_sum (f:=fun l => F.U i l * F.V j l)
    (fun l _ => mul_nonneg (F.left _ l) (F.right _ l)) (mem_univ _)

omit [NeZero n] in
theorem tight (h : privateAt F i k j) : F.U i k * F.V j k = slack n i j := by
  rw [F.prod]
  symm
  apply sum_eq_single_of_mem k (mem_univ _)
  intro l _ hl
  by_contra he
  have hw := mul_ne_zero_iff.mp he
  exact hl (h.2 l ⟨(F.left i l).lt_of_ne hw.1.symm,(F.right j l).lt_of_ne hw.2.symm⟩)

omit [NeZero n] in
theorem positive (h : live F i j k) : 0 < slack n i j :=
  (mul_pos h.1 h.2).trans_le (below F i j k)

theorem private_bound (h : privateAt F i k j) :
    pressure F i k * slack n i j ≤ mass n * F.U i k := by
  have he := trace_slack (i-1) j
  rw [sub_add_cancel,← tight F h] at he
  have hb : pressure F i k * F.V j k ≤ mass n := by
    unfold pressure mass
    linarith only [he,below F (i-1) j k,below F (i+1) j k]
  rw [← tight F h,mul_left_comm,mul_comm (mass n)]
  exact mul_le_mul_of_nonneg_left hb (F.left i k)

omit [NeZero n] in
theorem bounded_left {x : Fin n} (h : privateAt F i k j) :
    F.U x k / F.U i k ≤ slack n x j / slack n i j := by
  rw [← tight F h,div_le_div_iff₀ h.1.1 (mul_pos h.1.1 h.1.2)]
  rw [mul_left_comm,mul_comm (slack n x j)]
  exact mul_le_mul_of_nonneg_left (below F x j k) h.1.1.le

theorem adjacent (ha : privateAt F i k a) (hb : privateAt F i k b)
    (hab : (a-i).val < (b-i).val) : pressure F i k ≤ 0 := by
  have hp := positive F ha.1
  have hq := positive F hb.1
  have := before_step F.size hq
  have := (pos_index F.size).mp hp
  have hr : 0 < slack n i (b-1) := (pos_index F.size).mpr (by omega)
  have h₁ : F.U (i+1) k / F.U i k ≤ ratio i (b-1) :=
    (bounded_left F ha).trans (ratio_mono F.size hp hr (by omega))
  have ht := (add_le_add (bounded_left F (x:=i-1) hb) h₁).trans_eq (ratio_balance i b hq hr)
  rw [← add_div,div_le_iff₀ ha.1.1] at ht
  exact sub_nonpos.mpr ht

theorem unique (h : 0 < pressure F i k)
    (ha : privateAt F i k a) (hb : privateAt F i k b) : a = b := by
  rcases lt_trichotomy (a-i).val (b-i).val with e|e|e
  · exact (h.not_ge (adjacent F ha hb e)).elim
  · exact sub_left_inj.mp (Fin.ext e)
  exact (h.not_ge (adjacent F hb ha e)).elim

def gain (i j : Fin n) (k : Fin r) :=
  pressure F i k * slack n i j - mass n * F.U i k

theorem balanced (i j : Fin n) : ∑ k, gain F i j k * F.V j k = 0 := by
  simp only [gain,sub_mul,sum_sub_distrib,mul_assoc,← mul_sum,← F.prod]
  have hh := congrArg (fun x : ℝ => x * slack n i j) (sum_identity F i j)
  rw [sum_mul] at hh
  simpa only [mul_assoc,mul_comm (slack n i j),sub_eq_zero] using hh

def Closed (i j : Fin n) :=
  ∀ k, 0 < F.V j k → F.U i k = 0 → F.U (i-1) k = 0 ∧ F.U (i+1) k = 0

theorem uncovered (hc : Closed F i j) (h : ¬live F i j k) :
    gain F i j k * F.V j k = 0 := by
  rcases (F.right j k).eq_or_lt with he|he
  · rw [← he,mul_zero]
  have h₀ := (F.left i k).eq_or_lt.resolve_right (fun hy => h ⟨hy,he⟩)
  obtain ⟨h₁,h₂⟩ := hc k he h₀.symm
  simp [gain,pressure,← h₀,h₁,h₂]

theorem pos_of_gain (hl : live F i j k) (hg : 0 ≤ gain F i j k) :
    0 < pressure F i k := by
  have hm : 0 < mass n := trace_pos F.size
  exact pos_of_mul_pos_left ((mul_pos hm hl.1).trans_le (sub_nonneg.mp hg))
    (positive F hl).le

theorem local_bound (hl : live F i j k) (hg : 0 ≤ gain F i j k)
    (ht : privateAt F i k a) (ha : slack n i j ≤ slack n i a) :
    gain F i j k = 0 ∧ slack n i j = slack n i a := by
  have hp := pos_of_gain F hl hg
  have h₁ := sub_nonneg.mp hg
  have h₂ := mul_le_mul_of_nonneg_left ha hp.le
  have h₃ := private_bound F ht
  exact ⟨sub_eq_zero.mpr (le_antisymm (h₂.trans h₃) h₁),
    mul_left_cancel₀ hp.ne' (le_antisymm h₂ (h₃.trans h₁))⟩

omit [NeZero n] in
theorem same_value (ha : a ≠ j) (hb : b ≠ j)
    (h : slack n i j = slack n i a) (g : slack n i j = slack n i b) : a = b := by
  have he := (slack_equal ha.symm h).trans (slack_equal hb.symm g).symm
  exact Gon.root_inj n (mul_left_cancel₀ (nz j) he)

/-- A positive cell with two contributors and no new label in the adjacent rows
has a contributor with at most one private column in its row. That column, if
present, has strictly smaller slack. -/
theorem smaller (hc : Closed F i j) (hk : live F i j k)
    (hl : live F i j l) (hne : k ≠ l) :
    ∃ u, live F i j u ∧ 0 < pressure F i u ∧
      (∀ x y, privateAt F i u x → privateAt F i u y → x = y) ∧
      ∀ t, privateAt F i u t → slack n i t < slack n i j := by
  by_contra! hh
  have ht (u) (hu : live F i j u) (hg : 0 ≤ gain F i j u) :
      gain F i j u = 0 ∧ ∃ t, privateAt F i u t ∧ slack n i j = slack n i t := by
    have hp := pos_of_gain F hu hg
    obtain ⟨t,hvt,ht⟩ := hh u hu hp (fun _ _ => unique F hp)
    obtain ⟨h₀,he⟩ := local_bound F hu hg hvt ht
    exact ⟨h₀,t,hvt,he⟩
  have hnon (u) (_ : u ∈ (univ : Finset (Fin r))) : gain F i j u * F.V j u ≤ 0 := by
    by_cases hu : live F i j u
    · apply mul_nonpos_of_nonpos_of_nonneg _ (F.right j u)
      exact le_of_not_gt (fun h => h.ne ((ht u hu h.le).1.symm))
    exact (uncovered F hc hu).le
  have hg (u) (hu : live F i j u) : 0 ≤ gain F i j u := by
    have he := (sum_eq_zero_iff_of_nonpos hnon).mp (balanced F i j) u (mem_univ _)
    exact ((mul_eq_zero.mp he).resolve_right hu.2.ne').ge
  obtain ⟨a,ha,ea⟩ := (ht k hk (hg k hk)).2
  obtain ⟨b,hb,eb⟩ := (ht l hl (hg l hl)).2
  have haj : a ≠ j := fun h => hne (ha.2 l (h.symm ▸ hl)).symm
  have hbj : b ≠ j := fun h => hne (hb.2 k (h.symm ▸ hk))
  have h := same_value haj hbj ea eb
  exact hne (hb.2 k (h ▸ ha.1))

theorem strict_ratio (ha : 0 < slack n i a) (hb : 0 < slack n i b)
    (ht : (a-i).val < (b-i).val) (hn : 3 ≤ n) : ratio i a < ratio i b := by
  have := before_step hn hb
  have := (pos_index hn).mp ha
  have hbp : 0 < slack n i (b-1) := (pos_index hn).mpr (by omega)
  apply lt_of_le_of_lt (ratio_mono hn ha hbp (by omega))
  rw [ratio,ratio,div_lt_div_iff₀ hbp hb]
  have he := side_minor i (b-1)
  have hh := (step_slack i (b-1)).2.2
  rw [sub_add_cancel] at he hh
  rw [hh,mul_comm (slack n (i+1) (b-1))]
  have hp : 0 < slack n (i+1) i := by rw [defect];exact trace_pos hn
  nlinarith only [he,mul_pos hp hbp]

theorem floor_ratio (ha : privateAt F i k a) (hp : 0 < pressure F i k)
    (hprev : 0 < slack n i (a-1)) :
    ratio i (a-1) < F.U (i+1) k / F.U i k := by
  have hpos := positive F ha.1
  have hg := ratio_balance i a hpos hprev
  have hh := bounded_left F (x:=i-1) ha
  have hx : 2*cos (2*theta n) < F.U (i-1) k / F.U i k + F.U (i+1) k / F.U i k := by
    rw [← add_div,lt_div_iff₀ ha.1.1]
    exact sub_pos.mp hp
  linarith

theorem ceiling_ratio (ha : privateAt F (i+1) k a) (hp : 0 < pressure F (i+1) k)
    (h₀ : 0 < F.U i k) (hnext : 0 < slack n i (a+1)) :
    F.U (i+1) k / F.U i k < ratio i (a+1) := by
  have hs := positive F ⟨h₀,ha.1.2⟩
  have hu := positive F ha.1
  have hg := ratio_balance (i+1) (a+1)
    (show 0 < slack n (i+1) (a+1) by rw [(step_slack i a).2.2];exact hs)
    (by rw [add_sub_cancel_right]; exact hu)
  rw [add_sub_cancel_right,add_sub_cancel_right,(step_slack i a).2.2] at hg
  have hh := bounded_left F (x:=i+1+1) ha
  have hx : 2*cos (2*theta n) < F.U i k / F.U (i+1) k + F.U (i+1+1) k / F.U (i+1) k := by
    rw [← add_div,lt_div_iff₀ ha.1.1]
    simpa only [add_sub_cancel_right] using sub_pos.mp hp
  unfold ratio at hg ⊢
  rw [(step_slack i a).2.2,div_lt_div_iff₀ h₀ hnext]
  have hl : slack n i (a+1) / slack n i a < F.U i k / F.U (i+1) k := by linarith
  rw [div_lt_div_iff₀ hs ha.1.1] at hl
  rwa [mul_comm (slack n i (a+1)),mul_comm (F.U i k)] at hl

/-- At two adjacent rows with positive pressure in a fixed label, private
positions are stationary or retreat by exactly one step. -/
theorem consecutive (ha : privateAt F i k a) (hb : privateAt F (i+1) k b)
    (hp : 0 < pressure F i k) (hq : 0 < pressure F (i+1) k) :
    a = b ∨ a = b+1 := by
  have hs := positive F ha.1
  have ht := positive F (i:=i) (j:=b) (k:=k) ⟨ha.1.1,hb.1.2⟩
  have hg : ratio i b ≤ F.U (i+1) k / F.U i k := by
    rw [ratio,← tight F hb,div_le_div_iff₀ ht ha.1.1,mul_assoc,mul_comm (F.V b k)]
    exact mul_le_mul_of_nonneg_left (below F i b k) hb.1.1.le
  have hu : F.U (i+1) k / F.U i k ≤ ratio i a := bounded_left F ha
  have hle : (b-i).val ≤ (a-i).val :=
    le_of_not_gt (fun h => (strict_ratio hs ht h F.size).not_ge (hg.trans hu))
  rcases hle.eq_or_lt with h|h
  · exact Or.inl (sub_left_inj.mp (Fin.ext h.symm))
  have hn := F.size
  have h₁ := before_step hn hs
  have h₂ := (pos_index hn).mp ht
  have h₃ : (b+1-i).val = (b-i).val+1 := by
    rw [show b+1-i=b-i+1 by abel,Fin.val_add,Fin.val_one',
      Nat.mod_eq_of_lt (show 1 < n by omega),Nat.mod_eq_of_lt (by omega)]
  right
  by_contra hne
  have hx : (b+1-i).val ≠ (a-i).val := fun e => hne (sub_left_inj.mp (Fin.ext e.symm))
  have hprev : 0 < slack n i (a-1) := (pos_index hn).mpr (by omega)
  have hnext : 0 < slack n i (b+1) := (pos_index hn).mpr (by omega)
  exact (ratio_mono hn hnext hprev (by omega)).not_gt
    ((floor_ratio F ha hp hprev).trans (ceiling_ratio F hb hq ha.1.1 hnext))

def transverse (j : Fin n) (k : Fin r) :=
  F.V (j-1) k + F.V (j+1) k - 2*cos (2*theta n)*F.V j k

/-- A two-by-two slack identity bounds the sum of two adjacent contributions
in the same angular layer. Both may be shared with other labels. -/
theorem same_layer (k : Fin r) (hp : 0 < slack n i j) :
    F.U i k * F.V j k + F.U (i+1) k * F.V (j+1) k ≤ 2*slack n i j - mass n := by
  have h₁ := below F i j k
  have h₂ := below F (i+1) (j+1) k
  rw [(step_slack i j).2.2] at h₂
  have h₃ := mul_le_mul (below F i (j+1) k) (below F (i+1) j k)
    (mul_nonneg (F.left _ _) (F.right _ _))
    ((mul_nonneg (F.left _ _) (F.right _ _)).trans (below F i (j+1) k))
  have hs := side_minor i j
  rw [defect] at hs
  apply le_of_mul_le_mul_right _ hp
  unfold mass
  nlinarith only [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂),h₃,hs]

/-- The sum of the two pressures is controlled by the residual at any
cell outside the two nearest positive layers. -/
theorem pressure_sum (k : Fin r) (h₁ : 0 < slack n (i-1) j) (h₂ : 0 < slack n (i+1) j) :
    pressure F i k * F.V j k + transverse F j k * F.U i k ≤
      4*cos (2*theta n)*(slack n i j - F.U i k * F.V j k) := by
  have ht := trace_slack (i-1) j
  rw [sub_add_cancel] at ht
  have ha := same_layer F k h₁
  rw [sub_add_cancel] at ha
  have he : slack n i (j-1) = slack n (i+1) j := by
    simpa only [sub_add_cancel] using (step_slack i (j-1)).2.2.symm
  have hb := same_layer F k (he.symm ▸ h₂ : 0 < slack n i (j-1))
  rw [sub_add_cancel,he] at hb
  unfold pressure transverse
  unfold mass at ha hb
  linarith only [ha,hb,ht]

theorem opposite_pressure (h : privateAt F i k j)
    (h₁ : 0 < slack n (i-1) j) (h₂ : 0 < slack n (i+1) j)
    (hp : 0 < pressure F i k) : transverse F j k < 0 := by
  have hx := pressure_sum F k h₁ h₂
  rw [tight F h,sub_self,mul_zero] at hx
  have hy := mul_pos hp h.1.2
  exact neg_of_mul_neg_left (by linarith : transverse F j k * F.U i k < 0) h.1.1.le

/-- A retreat of the private column across two positively weighted rows
forces two distinct labels in the opposite corners. One leaves the support
in both directions and the other enters in both directions. -/
theorem retreat (ha : privateAt F i k (b+1)) (hb : privateAt F (i+1) k b)
    (hp : 0 < pressure F i k) (hq : 0 < pressure F (i+1) k) :
    ∃ u v, u ≠ k ∧ v ≠ k ∧ u ≠ v ∧
      live F i b u ∧ F.U (i+1) u = 0 ∧ F.V (b+1) u = 0 ∧
      live F (i+1) (b+1) v ∧ F.U i v = 0 ∧ F.V b v = 0 := by
  have hne : b+1 ≠ b := by
    intro he
    have hz : (1 : Fin n) = 0 := add_left_cancel (he.trans (add_zero b).symm)
    have := F.size
    have hs := congrArg Fin.val hz
    rw [Fin.val_one',Fin.val_zero,Nat.mod_eq_of_lt (by omega : 1 < n)] at hs
    omega
  have h₁ : ∃ u, live F i b u ∧ u ≠ k := by
    by_contra! hh
    exact hne (unique F hp ha ⟨⟨ha.1.1,hb.1.2⟩,hh⟩)
  have h₂ : ∃ v, live F (i+1) (b+1) v ∧ v ≠ k := by
    by_contra! hh
    exact hne (unique F hq ⟨⟨hb.1.1,ha.1.2⟩,hh⟩ hb)
  obtain ⟨u,hu,hu'⟩ := h₁
  obtain ⟨v,hv,hv'⟩ := h₂
  have hz : F.U (i+1) u = 0 := le_antisymm
    (le_of_not_gt (fun h => hu' (hb.2 _ ⟨h,hu.2⟩))) (F.left _ _)
  refine ⟨u,v,hu',hv',?_,hu,hz,?_,hv,?_,?_⟩
  · exact fun h => hv.1.ne (h ▸ hz.symm)
  · exact le_antisymm (le_of_not_gt (fun h => hu' (ha.2 _ ⟨hu.1,h⟩))) (F.right _ _)
  · exact le_antisymm (le_of_not_gt (fun h => hv' (ha.2 _ ⟨h,hv.2⟩))) (F.left _ _)
  exact le_antisymm (le_of_not_gt (fun h => hv' (hb.2 _ ⟨hv.1,h⟩))) (F.right _ _)

end RankCompetition.NR01.ContactTrace
