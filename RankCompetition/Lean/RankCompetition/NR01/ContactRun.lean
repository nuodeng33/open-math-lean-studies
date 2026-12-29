module

public import RankCompetition.NR01.ContactTrace

/-! A positive-pressure interval places a Lipschitz bound on the motion
of the private column. Only the two ends need a private column. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Real
open scoped Classical

namespace RankCompetition.NR01.ContactTrace

open RankCompetition.NR01.Odd Odd.Cubic

variable {n r : ℕ} [NeZero n] (F : Data n r) {i z : Fin n} {k : Fin r}

theorem push (h : 0 < pressure F (i+1) k)
    (hi : 0 < F.U i k) (hi' : 0 < F.U (i+1) k)
    (hz : 0 < slack n i z) (hz' : 0 < slack n (i+1) z)
    (hp : 0 < slack n (i+1) (z-1))
    (hh : ratio i z < F.U (i+1) k / F.U i k) :
    ratio (i+1) (z-1) < F.U (i+1+1) k / F.U (i+1) k := by
  have he := ratio_balance (i+1) z hz' hp
  rw [add_sub_cancel_right] at he
  have h₀ : F.U i k / F.U (i+1) k < slack n i z / slack n (i+1) z := by
    rw [div_lt_div_iff₀ hi' hz']
    rw [ratio,div_lt_div_iff₀ hz hi] at hh
    rwa [mul_comm (slack n (i+1) z),mul_comm (F.U (i+1) k)] at hh
  have hx : 2*cos (2*theta n) < F.U i k / F.U (i+1) k + F.U (i+1+1) k / F.U (i+1) k := by
    rw [← add_div,lt_div_iff₀ hi']
    simpa only [add_sub_cancel_right] using sub_pos.mp h
  linarith

def walk (i : Fin n) : ℕ → Fin n
  | 0 => i
  | t+1 => walk i t + 1

theorem barrier {a : Fin n} (ha : privateAt F i k a) (t : ℕ)
    (h : ∀ s : ℕ, s ≤ t → 0 < F.U (walk i s) k ∧ 0 < pressure F (walk i s) k)
    (hl : 2*t+3 ≤ (a-i).val) :
    ∃ z : Fin n, (z-(walk i t)).val + 2*t + 1 = (a-i).val ∧
      0 < slack n (walk i t) z ∧ ratio (walk i t) z < F.U (walk i t+1) k / F.U (walk i t) k := by
  have hn := F.size
  induction t with
  | zero =>
    have hp : 0 < pressure F i k := by exact (h 0 le_rfl).2
    have he := before_step hn (positive F ha.1)
    have hv : 0 < slack n i (a-1) := (pos_index hn).mpr (by omega)
    simp only [walk,add_zero,mul_zero]
    exact ⟨a-1,he,hv,floor_ratio F ha hp hv⟩
  | succ t ih =>
    obtain ⟨z,he,hz,hr⟩ := ih (fun s hs => h s (by omega)) (by omega)
    have hu := (h t (by omega)).1
    obtain ⟨hu',hp⟩ := h (t+1) le_rfl
    simp only [walk] at hu' hp ⊢
    have he' := back_dist (i:=z) (a:=walk i t) hn (by omega)
    have hz' : 0 < slack n (walk i t+1) z := (pos_index hn).mpr (by omega)
    have he'' := before_step hn hz'
    have hv : 0 < slack n (walk i t+1) (z-1) := (pos_index hn).mpr (by omega)
    exact ⟨z-1,by omega,hv,push F hp hu hu' hz hz' hv hr⟩

theorem bounded {a b : Fin n} (t : ℕ) (ha : privateAt F i k a)
    (hb : privateAt F (walk i t) k b)
    (h : ∀ s : ℕ, s ≤ t → 0 < F.U (walk i s) k ∧ 0 < pressure F (walk i s) k) :
    (a-i).val ≤ (b-walk i t).val + 2*t := by
  cases t with
  | zero =>
    have he : a = b := unique F (h 0 le_rfl).2 ha hb
    simp [he,walk]
  | succ t =>
    rw [walk] at hb ⊢
    by_contra! hh
    let u := walk i t
    have hn := F.size
    have hu : 0 < F.U u k := (h t (by omega)).1
    have hp : 0 < pressure F (u+1) k := (h (t+1) le_rfl).2
    have hq := positive F (i:=u) (j:=b) (k:=k) ⟨hu,hb.1.2⟩
    have hq' := positive F hb.1
    have h₁ := (pos_index hn).mp hq
    have h₂ := (pos_index hn).mp hq'
    have h₃ := back_dist (i:=b) (a:=u) hn (by omega)
    obtain ⟨z,hz,hz',hr⟩ := barrier F ha t (fun s hs => h _ (by omega)) (by omega)
    change (z-u).val + 2*t + 1 = (a-i).val at hz
    change (b-(u+1)).val + 2*(t+1) < (a-i).val at hh
    have hb' : (b+1-u).val = (b-u).val+1 := by
      rw [show b+1-u=b-u+1 by abel,Fin.val_add,Fin.val_one',
        Nat.mod_eq_of_lt (show 1 < n by omega),Nat.mod_eq_of_lt (by omega)]
    have hb'' : 0 < slack n u (b+1) := (pos_index hn).mpr (by omega)
    exact (ratio_mono hn hb'' hz' (by omega)).not_gt
      (hr.trans (ceiling_ratio F hb hp hu hb''))

theorem travel {a : Fin n} (t : ℕ) (ha : 0 < F.V a k)
    (h : ∀ s : ℕ, s ≤ t → 0 < F.U (walk i s) k) :
    (a-walk i t).val + t = (a-i).val := by
  induction t with
  | zero => simp [walk]
  | succ t ih =>
    have he := ih (fun s hs => h _ (by omega))
    have hp := positive F (i:=walk i t) (j:=a) (k:=k) ⟨h _ (by omega),ha⟩
    have := (pos_index F.size).mp hp
    have hb := back_dist (i:=a) (a:=walk i t) F.size (by omega)
    rw [walk]
    omega

theorem direction {a b : Fin n} (t : ℕ) (hp₀ : 0 < pressure F i k) (ha : privateAt F i k a)
    (hb : privateAt F (walk i t) k b)
    (h : ∀ s : ℕ, s ≤ t → 0 < F.U (walk i s) k) :
    (b-i).val ≤ (a-i).val := by
  by_contra! he
  have g (s : ℕ) (hs : s ≤ t) :
      slack n (walk i s) a * F.V b k < slack n (walk i s) b * F.V a k := by
    induction s with
    | zero =>
      rw [walk,← tight F ha,mul_assoc,mul_comm (F.V a k),← mul_assoc]
      apply mul_lt_mul_of_pos_right _ ha.1.2
      have hua : a ≠ b := fun h => he.ne (congrArg (fun x => (x-i).val) h)
      by_contra! hbad
      have hbe : F.U i k * F.V b k = slack n i b :=
        le_antisymm (below F _ _ _) hbad
      have hp : privateAt F i k b := by
        refine ⟨⟨ha.1.1,hb.1.2⟩,?_⟩
        intro l hh
        by_contra hne
        have heq : ∑ u ∈ univ.erase k, F.U i u * F.V b u = 0 := by
          have hh := F.prod i b
          rw [← add_sum_erase _ _ (mem_univ k),hbe] at hh
          linarith
        exact (mul_pos hh.1 hh.2).ne ((sum_eq_zero_iff_of_nonneg
          (fun u (_ : u ∈ univ.erase k) => mul_nonneg (F.left i u) (F.right b u))).mp
            heq l (mem_erase.mpr ⟨hne,mem_univ _⟩)).symm
      exact hua (unique F hp₀ ha hp)
    | succ s ih =>
      have hs' : s ≤ t := by omega
      have hv := h s hs'
      have hp := positive F (i:=walk i s) (j:=a) (k:=k) ⟨hv,ha.1.2⟩
      have hq := positive F (i:=walk i s) (j:=b) (k:=k) ⟨hv,hb.1.2⟩
      have he' := travel F (i:=i) s ha.1.2 (fun u hu => h _ (hu.trans hs'))
      have he'' := travel F (i:=i) s hb.1.2 (fun u hu => h _ (hu.trans hs'))
      have hle := strict_ratio hp hq (by omega) F.size
      rw [ratio,ratio,div_lt_div_iff₀ hp hq] at hle
      rw [walk]
      apply lt_of_mul_lt_mul_right _ hq.le
      have h₀ := (upper n F.size).nonneg (walk i s+1) b
      calc
        _ = slack n (walk i s+1) a * slack n (walk i s) b * F.V b k := by ring
        _ < slack n (walk i s+1) b * slack n (walk i s) a * F.V b k :=
          mul_lt_mul_of_pos_right hle hb.1.2
        _ = slack n (walk i s+1) b * (slack n (walk i s) a * F.V b k) := by ring
        _ ≤ slack n (walk i s+1) b * (slack n (walk i s) b * F.V a k) :=
          mul_le_mul_of_nonneg_left (ih hs').le h₀
        _ = _ := by ring
  have gg := g t le_rfl
  rw [← tight F hb,mul_assoc,mul_comm (F.V b k),← mul_assoc] at gg
  exact gg.not_ge (mul_le_mul_of_nonneg_right (below F _ _ _) hb.1.2.le)

/-- Successive positive pressures allow at most a unit retreat per step,
even when the intermediate rows have no private column. -/
theorem interval {a b : Fin n} (t : ℕ) (ha : privateAt F i k a)
    (hb : privateAt F (walk i t) k b)
    (h : ∀ s : ℕ, s ≤ t → 0 < F.U (walk i s) k ∧ 0 < pressure F (walk i s) k) :
    (b-i).val ≤ (a-i).val ∧ (a-i).val ≤ (b-i).val + t := by
  have hu (s) (hs : s ≤ t) := (h s hs).1
  have ht := travel F t hb.1.2 hu
  have hl := bounded F t ha hb h
  exact ⟨direction F t (h 0 (Nat.zero_le _)).2 ha hb hu,by omega⟩

def weight (n s : ℕ) := sin (2*((s:ℝ)+1)*theta n)

omit [NeZero n] in
theorem weight_pos {s : ℕ} (hn : 2*(s+1) < n) : 0 < weight n s := by
  have ht := positive_step (show 0 < n by omega)
  apply sin_pos_of_pos_of_lt_pi
  · positivity
  rw [← full_turn (show 0 < n by omega)]
  apply mul_lt_mul_of_pos_right _ ht
  exact_mod_cast hn

omit [NeZero n] in
theorem weight_nonneg {s : ℕ} (hn : 2*(s+1) ≤ n) : 0 ≤ weight n s := by
  have ht := positive_step (show 0 < n by omega)
  apply sin_nonneg_of_nonneg_of_le_pi
  · positivity
  rw [← full_turn (show 0 < n by omega)]
  apply mul_le_mul_of_nonneg_right _ ht.le
  exact_mod_cast hn

theorem recur (n s : ℕ) :
    weight n s + weight n (s+2) = 2*cos (2*theta n)*weight n (s+1) := by
  unfold weight
  push_cast
  let x := 2*((s:ℝ)+1+1)*theta n
  rw [show 2*((s:ℝ)+1)*theta n = x - 2*theta n by dsimp [x];ring,
    show 2*((s:ℝ)+2+1)*theta n = x + 2*theta n by dsimp [x];ring,sin_sub,sin_add]
  dsimp [x]
  ring

theorem growth (t : ℕ) (h₀ : F.U (i-1) k = 0) (hn : 2*(t+1) < n)
    (hp : ∀ s : ℕ, s ≤ t → 0 < pressure F (walk i s) k) :
    F.U (walk i t) k * weight n (t+1) < F.U (walk i t+1) k * weight n t := by
  induction t with
  | zero =>
    have he : weight n 1 = 2*cos (2*theta n)*weight n 0 := by
      unfold weight
      norm_num
      rw [show 4*theta n = 2*(2*theta n) by ring,sin_two_mul]
      ring
    have hh : 0 < pressure F i k := hp 0 le_rfl
    rw [pressure,h₀,zero_add] at hh
    rw [walk,he]
    nlinarith only [mul_pos hh (weight_pos hn)]
  | succ t ih =>
    have hh := hp (t+1) le_rfl
    rw [walk,pressure,add_sub_cancel_right] at hh
    have ht := ih (by omega) (fun s hs => hp _ (by omega))
    rw [walk]
    linarith only [ht,mul_pos hh (weight_pos hn),congrArg
      (fun z : ℝ => z * F.U (walk i t+1) k) (recur n t)]

/-- A block between two zeros, of length at most half the circumference
minus one, cannot have strictly positive pressure throughout. -/
theorem short_block (t : ℕ) (hn : 2*(t+2) ≤ n) (h₀ : F.U (i-1) k = 0)
    (ht : F.U (walk i t+1) k = 0) :
    ∃ s : ℕ, s ≤ t ∧ pressure F (walk i s) k ≤ 0 := by
  by_contra! h
  have hh := growth F t h₀ (by omega) h
  rw [ht,zero_mul] at hh
  exact hh.not_ge (mul_nonneg (F.left _ _) (weight_nonneg hn))

end RankCompetition.NR01.ContactTrace
