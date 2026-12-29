module

public import RankCompetition.NR01.GaleEightPositive

/-! A spoke carries a positive multiple of the entire slack row. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Gale.Small

open RankCompetition.NR01.Odd Odd.Gon Transfer

variable {n m : ℕ} [NeZero n] {p : Pair n m}

namespace Chart

variable (C : Chart p) {a b c : Label m} {i j : Fin n} {U X Y : Face m}


omit [NeZero n] in
theorem evaluate (q : Form m) (j : Fin n) :
    signal p q j = ∑ k, coef q (C.order k) * C.entry k j :=
  (expand_form q (p.H j)).symm.trans
    (Equiv.sum_comp C.order (fun k => coef q k * p.H j k)).symm

omit [NeZero n] in
theorem Supported.zero {C : Chart p} {q : Form m} (h : C.Supported U q) (hz : C.Held U j) :
    signal p q j = 0 := by
  rw [C.evaluate]
  apply sum_eq_zero
  intro k _
  by_cases hk : k ∈ U
  · rw [hz k hk,mul_zero]
  rw [(h k).2 hk,zero_mul]

omit [NeZero n] in
theorem slack_mem (i : Fin n) : slack n i ∈ hull n := by
  have h : slack n i = column i.rev := by
    funext j
    rw [column,Gon.symm,← rev_entry,Fin.rev_rev]
  rw [h]
  exact column_mem _

theorem zero_twice (hn : Viable n m) {v : Fin n → ℝ} (hv : v ∈ hull n)
    (ha : v i = 0) (hb : v (i+1) = 0) {k : Fin n} (hk : v k ≠ 0) :
    slack n i = (slack n i k / v k) • v := by
  let t := slack n i k / v k
  let w := slack n i - t • v
  have hw : w ∈ hull n := (hull n).sub_mem (slack_mem _) ((hull n).smul_mem _ hv)
  have hi : w i = 0 := by
    simp [w,ha,(Odd.Cubic.zero_at (by have := hn.size; omega)).mpr (Or.inl rfl : i = i ∨ i = i+1)]
  have hj : w (i+1) = 0 := by
    simp [w,hb,(Odd.Cubic.zero_at (by have := hn.size; omega)).mpr (Or.inr rfl : i+1 = i ∨ i+1 = i+1)]
  have hl : w k = 0 := by simp [w,t,div_mul_cancel₀ _ hk]
  change slack n i = t • v
  apply sub_eq_zero.mp
  by_contra he
  have hh := (circular hw).few Function.injective_id he
  have hu : ({i,i+1,k} : Finset (Fin n)) ⊆ univ.filter fun j => w j = 0 :=
    insert_subset (mem_filter.mpr ⟨mem_univ _,hi⟩)
      (insert_subset (mem_filter.mpr ⟨mem_univ _,hj⟩)
        (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _,hl⟩)))
  have hle := (card_le_card hu).trans hh
  have hne : i ≠ i+1 := (Odd.Cubic.cyclic_step (by have := hn.size; omega) i).1
  have h₀ : i ≠ k := by rintro rfl; contradiction
  have h₁ : i+1 ≠ k := by rintro rfl; contradiction
  rw [card_insert_of_notMem (by simp [hne,h₀]),card_insert_of_notMem (by simp [h₁]),
    card_singleton] at hle
  omega

theorem row (hn : Viable n m) (h : C.Carries U i) :
    ∃ w : Label m → ℝ, (∀ k, 0 ≤ w k) ∧ (∀ k ∉ U, w k = 0) ∧
      ∀ j, slack n i j = ∑ k, w k * C.entry k j := by
  obtain ⟨q,hq,hnz,hs⟩ := C.supported_spoke hn h.1
  obtain ⟨k,hk⟩ := Function.ne_iff.mp hnz
  have he := zero_twice hn hq.mem (hs.zero h.2.1) (hs.zero h.2.2) hk
  have hp : 0 ≤ slack n i k := by
    rw [← Fin.rev_rev i,rev_entry,← p.prod]
    exact sum_nonneg fun a _ => mul_nonneg (p.u_nn _ _) (p.h_nn _ _)
  have hv : 0 ≤ signal p q k := by
    rw [C.evaluate]
    exact sum_nonneg fun a _ => mul_nonneg (hs a).1 (C.entry_nn _ _)
  refine ⟨fun a => slack n i k / signal p q k * coef q (C.order a),
    fun a => mul_nonneg (div_nonneg hp hv) (hs a).1,?_,?_⟩
  · intro a ha
    simp only [(hs a).2 ha,mul_zero]
  intro j
  calc
    _ = slack n i k / signal p q k * signal p q j := congrFun he j
    _ = _ := by
      rw [C.evaluate q j,mul_sum]
      exact sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm

end Chart

end RankCompetition.NR01.Gale.Small
