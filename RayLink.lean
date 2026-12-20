module
public import RayChecks
@[expose] public section

/-! Scaled raw rays cover every simultaneous training/probe tie. The
exceptional list is finite, explicit and rational, and the balance whose
vanishing it tests is the original signed weighted ReLU sum. -/
open Finset
noncomputable section
namespace MAIS.CoinLine.Mixed.Ray
variable {L : ℕ} {u : Hidden} {ε : ℝ}

def balance (L : ℕ) (ε : ℝ) (u : Hidden) :=
  ∑ j : Datum L, weight ε j * label j * max (g u j) 0

def exceptional (L : ℕ) : Finset ℚ :=
  (univ.filter fun t : Bool × Datum L => 0 < A t.1 t.2 ∧ C t.1 t.2 ≤ 0).image
    fun t => (A t.1 t.2 : ℚ)/(A t.1 t.2 - C t.1 t.2)

theorem cover (i : Datum L) (hp : gate u (probe L) = 0) (hi : g u i = 0) :
    ∃ (s : Bool) (a : ℝ), 0 ≤ a ∧ ∀ j : Datum L, g u j = a * (zed s i j : ℝ) := by
  have hc : 0 < (c i:ℝ) := by exact_mod_cast (encoded i).2.1
  let t : ℝ := -u.2.1 / (c i:ℝ)
  have ht : t * (c i:ℝ) = -u.2.1 := div_mul_cancel₀ _ hc.ne'
  have hz : u.1 + u.2.1 * (h L:ℝ) = 0 := by
    simpa only [gate, probe, h, Int.cast_natCast, mul_zero, add_zero] using hp
  have hx : u.1 + u.2.1 * (p i:ℝ) + u.2.2 * (c i:ℝ) = 0 := hi
  have hu : u.2.2 = t*((p i:ℝ)-h L) := by
    apply mul_right_cancel₀ hc.ne'
    rw [mul_right_comm,ht]
    linarith only [hx,hz]
  have hw : ∃ s : Bool, ∃ a : ℝ, 0 ≤ a ∧ t = a*(sign s:ℝ) := by
    rcases le_total 0 t with ht|ht
    · exact ⟨true,t,ht,by simp [sign]⟩
    · exact ⟨false,-t,neg_nonneg.mpr ht,by simp [sign]⟩
  obtain ⟨s,a,ha,he⟩ := hw
  refine ⟨s,a,ha,fun j => ?_⟩
  unfold g gate x zed
  push_cast
  rw [← mul_assoc,← he,mul_add,← mul_assoc t,mul_right_comm t,ht,hu]
  linarith only [hz]

theorem rel_cast (s : Bool) (i j : Datum L) :
    (rel s i j:ℝ) = max (zed s i j : ℝ) 0 := by simp [rel]

theorem A_nonneg (s : Bool) (i : Datum L) : 0 ≤ A s i := by
  unfold A
  apply mul_nonneg (by positivity)
  apply sum_nonneg
  intro j _
  split
  · exact le_max_right _ _
  · exact le_rfl

theorem balance_eq {s : Bool} {a : ℝ} {i : Datum L} (ha : 0 ≤ a)
    (he : ∀ j : Datum L, g u j = a * (zed s i j : ℝ)) :
    (L:ℝ)^2 * balance L ε u = a*((1-ε)*(A s i : ℝ)+ε*(C s i : ℝ)) := by
  have hl : 0 < (L:ℝ) := Lpos i.1
  unfold balance A C
  push_cast
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [he j,rel_cast]
  have he' : max (a * (zed s i j:ℝ)) 0 = a * max (zed s i j:ℝ) 0 := by
    rw [mul_max_of_nonneg _ _ ha,mul_zero]
  rw [he']
  unfold sgn weight
  by_cases hj : j.1.val = 0
  · have ht : p j < c j := by
      have hm := encoded j
      have hc := hm.2.2.2.2.mp hj
      omega
    simp only [hj,ht,if_true,label,Int.cast_one]
    field_simp
  · by_cases hk : p j < c j <;> simp [hj,label,hk] <;> field_simp

def supported (L : ℕ) : Prop := L = 4 ∨ L = 5 ∨ L = 8 ∨ L = 16

theorem no_persistent (hl : supported L) (s : Bool) (i : Datum L) (ha : A s i = 0)
    (hc : C s i = 0) (j : Datum L) : zed s i j ≤ 0 := by
  have h : check L = true := by
    rcases hl with rfl|rfl|rfl|rfl
    · exact check_four
    · exact check_five
    · exact check_eight
    · exact check_sixteen
  unfold check at h
  exact of_decide_eq_true h s i ha hc j

theorem obstruction (hl : supported L) (hε : 0 < ε) (h1 : ε ≤ 1)
    (hp : gate u (probe L) = 0) (ht : ∃ i : Datum L, g u i = 0)
    (ha : ∃ j : Datum L, 0 < g u j) (hb : balance L ε u = 0) :
    ∃ q ∈ exceptional L, ε = (q:ℝ) := by
  obtain ⟨i,hi⟩ := ht
  obtain ⟨s,a,ha0,he⟩ := cover i hp hi
  obtain ⟨j,hj⟩ := ha
  rw [he j] at hj
  have hpos : 0 < a := lt_of_le_of_ne ha0 (by rintro h; simp [← h] at hj)
  have h := balance_eq (ε := ε) ha0 he
  rw [hb,mul_zero,eq_comm,mul_eq_zero] at h
  have hlin := h.resolve_left hpos.ne'
  have hA : 0 < A s i := by
    by_contra! hh
    have hz := le_antisymm hh (A_nonneg s i)
    rw [hz,Int.cast_zero,mul_zero,zero_add,mul_eq_zero] at hlin
    have hc : C s i = 0 := by exact_mod_cast hlin.resolve_left hε.ne'
    have hn : (zed s i j:ℝ) ≤ 0 := by exact_mod_cast no_persistent hl s i hz hc j
    exact hj.not_ge (mul_nonpos_of_nonneg_of_nonpos ha0 hn)
  have hA' : 0 < (A s i:ℝ) := by exact_mod_cast hA
  have hC' : (C s i:ℝ) ≤ 0 := by
    by_contra! hh
    exact (add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr h1) hA'.le)
      (mul_pos hε hh)).ne' hlin
  have hC : C s i ≤ 0 := by exact_mod_cast hC'
  refine ⟨_,Finset.mem_image.mpr ⟨(s,i),Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA,hC⟩,rfl⟩,?_⟩
  push_cast
  rw [eq_div_iff (sub_pos.mpr (hC'.trans_lt hA')).ne']
  linarith only [hlin]

theorem four_forward {q : ℚ} (hq : q ∈ exceptional 4) :
    q = 4/11 ∨ q = 16/25 ∨ q = 48/67 ∨ q = 24/29 ∨ q = 13/14 := by
  obtain ⟨⟨s,i⟩,hi,hEq⟩ := mem_image.mp hq
  obtain ⟨ha,hc⟩ := (mem_filter.mp hi).2
  change 0 < A s i at ha
  change C s i ≤ 0 at hc
  change (A s i : ℚ)/(A s i - C s i) = q at hEq
  have h := five_four
  unfold checkFour at h
  have hf := of_decide_eq_true h s i ha hc
  have hh : (0:ℚ) < A s i - (C s i:ℚ) := by
    exact_mod_cast sub_pos.mpr (hc.trans_lt ha)
  rw [← hEq]
  unfold five at hf
  rcases hf with h|h|h|h|h
  · left
    rw [div_eq_div_iff hh.ne' (by norm_num),mul_comm]
    exact_mod_cast h
  · right; left
    rw [div_eq_div_iff hh.ne' (by norm_num),mul_comm]
    exact_mod_cast h
  · right; right; left
    rw [div_eq_div_iff hh.ne' (by norm_num),mul_comm]
    exact_mod_cast h
  · right; right; right; left
    rw [div_eq_div_iff hh.ne' (by norm_num),mul_comm]
    exact_mod_cast h
  · right; right; right; right
    rw [div_eq_div_iff hh.ne' (by norm_num),mul_comm]
    exact_mod_cast h

theorem four_backward {q : ℚ}
    (h : q = 4/11 ∨ q = 16/25 ∨ q = 48/67 ∨ q = 24/29 ∨ q = 13/14) :
    q ∈ exceptional 4 := by
  rcases h with rfl|rfl|rfl|rfl|rfl
  · let i : Datum 4 := (0,2)
    have hA : A false i = 16 := by unfold i; decide +kernel
    have hC : C false i = -28 := by unfold i; decide +kernel
    exact mem_image.mpr ⟨(false,i),mem_filter.mpr ⟨mem_univ _,by
      change 0 < A false i ∧ C false i ≤ 0
      norm_num [hA,hC]⟩,by norm_num [hA,hC]⟩
  · let i : Datum 4 := (0,1)
    have hA : A false i = 48 := by unfold i; decide +kernel
    have hC : C false i = -27 := by unfold i; decide +kernel
    exact mem_image.mpr ⟨(false,i),mem_filter.mpr ⟨mem_univ _,by
      change 0 < A false i ∧ C false i ≤ 0
      norm_num [hA,hC]⟩,by norm_num [hA,hC]⟩
  · let i : Datum 4 := (1,1)
    have hA : A false i = 48 := by unfold i; decide +kernel
    have hC : C false i = -19 := by unfold i; decide +kernel
    exact mem_image.mpr ⟨(false,i),mem_filter.mpr ⟨mem_univ _,by
      change 0 < A false i ∧ C false i ≤ 0
      norm_num [hA,hC]⟩,by norm_num [hA,hC]⟩
  · let i : Datum 4 := (0,0)
    have hA : A false i = 96 := by unfold i; decide +kernel
    have hC : C false i = -20 := by unfold i; decide +kernel
    exact mem_image.mpr ⟨(false,i),mem_filter.mpr ⟨mem_univ _,by
      change 0 < A false i ∧ C false i ≤ 0
      norm_num [hA,hC]⟩,by norm_num [hA,hC]⟩
  · let i : Datum 4 := (1,0)
    have hA : A false i = 104 := by unfold i; decide +kernel
    have hC : C false i = -8 := by unfold i; decide +kernel
    exact mem_image.mpr ⟨(false,i),mem_filter.mpr ⟨mem_univ _,by
      change 0 < A false i ∧ C false i ≤ 0
      norm_num [hA,hC]⟩,by norm_num [hA,hC]⟩

theorem four_exact {q : ℚ} :
    q ∈ exceptional 4 ↔ q = 4/11 ∨ q = 16/25 ∨ q = 48/67 ∨ q = 24/29 ∨ q = 13/14 :=
  ⟨four_forward,four_backward⟩

theorem supporting (hl : supported L) (hε : 0 < ε) (h1 : ε ≤ 1)
    (hg : ∀ q ∈ exceptional L, ε ≠ (q:ℝ))
    (hp : gate u (probe L) = 0) (ht : ∃ i : Datum L, g u i = 0)
    (hb : balance L ε u = 0) : ∀ j : Datum L, g u j ≤ 0 := by
  intro j
  by_contra! hj
  obtain ⟨q,hq,he⟩ := obstruction hl hε h1 hp ht ⟨j,hj⟩ hb
  exact hg q hq he

theorem four_small (he : ε = 1/50 ∨ ε = 1/5) : ∀ q ∈ exceptional 4, ε ≠ (q:ℝ) := by
  intro q hq
  rcases four_forward hq with rfl|rfl|rfl|rfl|rfl <;> rcases he with rfl|rfl <;> norm_num

#print axioms supporting
#print axioms four_small
#print axioms four_exact
#print axioms obstruction
end MAIS.CoinLine.Mixed.Ray
