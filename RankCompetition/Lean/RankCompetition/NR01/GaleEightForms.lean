module

public import RankCompetition.NR01.GaleEightSpokes

/-!
# Affine relations from two or three ordered slopes
-/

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

def atom (k : Label m) : Form m := (C.x (C.order k))⁻¹ • LinearMap.proj (C.order k)

def chord (a b : Label m) : Form m := C.atom a - C.atom b

def triple (a b c : Label m) (r s : ℝ) : Form m := r • C.atom a - C.atom b + s • C.atom c

omit [NeZero n] in
theorem atom_eq (k : Label m) (z : Label m → ℝ) : C.atom k z = C.value k z := by
  simp [atom,value,div_eq_mul_inv,mul_comm]

omit [NeZero n] in
theorem atom_x (k : Label m) : C.atom k C.x = 1 := by
  rw [C.atom_eq,value,div_self (C.live _)]

omit [NeZero n] in
theorem atom_y (k : Label m) : C.atom k C.y = C.slope k := C.atom_eq _ _

omit [NeZero n] in
theorem atom_single (k : Label m) : coef (C.atom k) (C.order k) ≠ 0 := by
  simp [coef,C.atom_eq,value,C.live]

omit [NeZero n] in
theorem other_single {k l : Label m} (h : C.order k ≠ l) : coef (C.atom k) l = 0 := by
  simp [coef,C.atom_eq,value,h]

omit [NeZero n] in
theorem atom_zero (h : C.Held U i) (ha : a ∈ U) : C.atom a (p.H i) = 0 := by
  have he : p.H i (C.order a) = 0 := h a ha
  rw [C.atom_eq,value,he,zero_div]

omit [NeZero n] in
theorem chord_descends (he : C.slope a = C.slope b) : Descends p (C.chord a b) := by
  apply C.span <;> simp [chord,C.atom_x,C.atom_y,he]

theorem chord_ne (hn : Viable n m) (hab : a < b) : signal p (C.chord a b) ≠ 0 := by
  apply signal_ne p hn (S := {C.order a,C.order b})
  · have := card_insert_le (C.order a) {C.order b}
    rw [card_singleton] at this
    omega
  · intro k hk
    simp only [mem_insert,mem_singleton,not_or] at hk
    change coef (C.atom a) k - coef (C.atom b) k = 0
    rw [C.other_single (Ne.symm hk.1),C.other_single (Ne.symm hk.2),sub_zero]
  refine ⟨C.order b,?_⟩
  change coef (C.atom a) (C.order b) - coef (C.atom b) (C.order b) ≠ 0
  rw [C.other_single (C.order.injective.ne hab.ne),zero_sub]
  exact neg_ne_zero.mpr (C.atom_single _)

omit [NeZero n] in
theorem interpolate (hab : a < b) (hbc : b < c) :
    ∃ r s : ℝ, 0 ≤ r ∧ 0 ≤ s ∧ Descends p (C.triple a b c r s) := by
  have h₁ : C.slope a ≤ C.slope b := C.sorted hab.le
  have h₂ : C.slope b ≤ C.slope c := C.sorted hbc.le
  rcases (h₁.trans h₂).eq_or_lt with he|he
  · have he' := h₁.antisymm (h₂.trans_eq he.symm)
    refine ⟨1,0,zero_le_one,le_rfl,?_⟩
    apply C.span <;> simp [triple,C.atom_x,C.atom_y,he']
  have hp := sub_pos.mpr he
  let r := (C.slope c - C.slope b) / (C.slope c - C.slope a)
  let s := (C.slope b - C.slope a) / (C.slope c - C.slope a)
  refine ⟨r,s,div_nonneg (sub_nonneg.mpr h₂) hp.le,div_nonneg (sub_nonneg.mpr h₁) hp.le,?_⟩
  apply C.span <;> simp only [triple,LinearMap.add_apply,LinearMap.sub_apply,
    LinearMap.smul_apply,C.atom_x,C.atom_y,smul_eq_mul,r,s] <;> field_simp <;> ring

theorem triple_ne (hn : Viable n m) (hab : a < b) (hbc : b < c) (r s : ℝ) :
    signal p (C.triple a b c r s) ≠ 0 := by
  apply signal_ne p hn (S := {C.order a,C.order b,C.order c})
  · have h := card_insert_le (C.order a) {C.order b,C.order c}
    have h' := card_insert_le (C.order b) {C.order c}
    rw [card_singleton] at h'
    omega
  · intro k hk
    simp only [mem_insert,mem_singleton,not_or] at hk
    change r * coef (C.atom a) k - coef (C.atom b) k + s * coef (C.atom c) k = 0
    rw [C.other_single (Ne.symm hk.1),C.other_single (Ne.symm hk.2.1),
      C.other_single (Ne.symm hk.2.2)]
    ring
  refine ⟨C.order b,?_⟩
  change r * coef (C.atom a) (C.order b) - coef (C.atom b) (C.order b) +
    s * coef (C.atom c) (C.order b) ≠ 0
  rw [C.other_single (C.order.injective.ne hab.ne),C.other_single (C.order.injective.ne hbc.ne'),
    mul_zero,mul_zero,zero_sub,add_zero]
  exact neg_ne_zero.mpr (C.atom_single _)

end Chart

end RankCompetition.NR01.Gale.Small
