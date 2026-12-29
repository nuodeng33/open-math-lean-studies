import MirrorProjector

noncomputable section
namespace ProjectSign
variable {K G M : Type} [Field K] [CharZero K] [Group G] [Fintype G] [Monoid M]

variable {ι : Type} [DecidableEq ι] [Fintype ι]

def reflWeight (K : Type) [Field K] (j : ι) (a : ι → ι) : K :=
  ∏ i, if a i = j then (-1:K) else 1

def reflect (K : Type) [Field K] (j : ι) : Module.End K (Table ι K) where
  toFun v a := reflWeight K j a * v a
  map_add' v w := by funext a; exact mul_add _ _ _
  map_smul' c v := by funext a; exact mul_left_comm _ _ _

omit [CharZero K] in
theorem reflSq (j : ι) (a : ι → ι) :
    reflWeight K j a * reflWeight K j a = 1 := by
  unfold reflWeight
  rw [←Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro i _
  by_cases he : a i = j <;> simp [he]

omit [CharZero K] in
theorem involution (j : ι) (v : Table ι K) :
    reflect K j (reflect K j v) = v := by
  funext a
  change reflWeight K j a * (reflWeight K j a * v a) = v a
  rw [← mul_assoc,reflSq,one_mul]

omit [CharZero K] in
theorem sameWeight (j : ι) (a : ι → ι) (p : Equiv.Perm ι) :
    reflWeight K j (a ∘ p) = reflWeight K j a :=
  Equiv.prod_comp p (fun i => if a i = j then (-1:K) else 1)

omit [CharZero K] in
theorem commutes (j : ι) (s : Signed ι) (v : Table ι K) :
    reflect K j (tableAct K ι s v) = tableAct K ι s (reflect K j v) := by
  funext a
  change reflWeight K j a * (polarity K s * v (a ∘ s.perm)) =
    polarity K s * (reflWeight K j (a ∘ s.perm) * v (a ∘ s.perm))
  rw [sameWeight,mul_left_comm]

omit [CharZero K] in
theorem commutesProjector (j : ι) (v : Table ι K) :
    reflect K j (projector ι K v) = projector ι K (reflect K j v) := by
  simp only [projector,avg,LinearMap.smul_apply,LinearMap.sum_apply,map_smul,map_sum,commutes]

omit [CharZero K] in
theorem signOnVolume (j : ι) :
    reflect K j (vol ι K) = -vol ι K := by
  funext a
  change reflWeight K j a * vol ι K a = -vol ι K a
  by_cases h : Function.Bijective a
  · have he : reflWeight K j a = -1 := by
      change reflWeight K j (id ∘ Equiv.ofBijective a h) = -1
      rw [sameWeight]
      simp [reflWeight]
    rw [he,neg_one_mul]
  · rw [valueBad h,mul_zero,neg_zero]

theorem invisibility (j : ι) {v : Table ι K} (h : reflect K j v = v) :
    projector ι K v = 0 := by
  have he := commutesProjector j v
  rw [h,coefficient v,map_smul,signOnVolume,smul_neg] at he
  rw [coefficient v]
  have ha : (2:K) • (projector ι K v id • vol ι K) = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp he.symm
  exact (smul_eq_zero.mp ha).resolve_left two_ne_zero


end ProjectSign
