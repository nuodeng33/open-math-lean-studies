import RiverProbe

namespace FieldShape
open Matrix
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem push_all {t c : Box ι} {p s : ℚ}
    (hr : t*tᵀ=1) (h : c*t=tᵀ*c) (u v w : Box ι) :
    leg p s tᵀ*(c*u-c*w)+rowWeight p tᵀ*(c*v-c*w) =
      c*(leg p s t*(u-w)+rowWeight p t*(v-w)) := by
  have hm : c*tᵀ=t*c := by
    calc
      _ = (t*tᵀ)*(c*tᵀ) := by rw [hr,one_mul]
      _ = t*(tᵀ*c)*tᵀ := by simp only [mul_assoc]
      _ = _ := by rw [←h,mul_assoc,mul_assoc,hr,mul_one]
  have hk : c*skew t=skew tᵀ*c := by
    rw [skew,skew,transpose_transpose,mul_sub,←mul_assoc c,h,mul_assoc,h,
        ←mul_assoc c,hm,mul_assoc,hm,sub_mul,mul_assoc,mul_assoc]
  have ha : c*rowWeight p t=rowWeight p tᵀ*c := by
    simp only [rowWeight,mul_smul_comm,smul_mul_assoc,mul_add,add_mul,mul_one,
      one_mul,hk]
  have hb : c*leg p s t=leg p s tᵀ*c := by
    simp only [leg,rim,transpose_transpose,mul_sub,sub_mul,mul_add,add_mul,
      mul_smul_comm,smul_mul_assoc,one_mul,mul_one,h,hm,ha]
  rw [←mul_sub c,←mul_sub c,mul_add,←mul_assoc c,←mul_assoc c,ha,hb,mul_assoc,mul_assoc]

def concert (p s : ℚ) (t c : Box ι) := ∀ u v w : Box ι,
  allowed p s t u v w ↔ allowed p s tᵀ (c*u) (c*v) (c*w)

theorem concert_iff {p : ℚ} {s : ℚ} {t c : Box ι} {n : ℕ}
    (hl : tᵀ*t=1) (hr : t*tᵀ=1) (hn : Odd n) (ht : t^n=1)
    (hp : p ≠ 0) (hc : IsUnit c) :
    concert p s t c ↔ c*t=tᵀ*c := by
  constructor
  · intro ha
    have he := (ha _ _ _).mp (test_source p s hl hr)
    rw [mul_zero] at he
    exact detect_spin hl hr hn ht hp ((test_target hp s t c).mp he)
  · intro he u v w
    unfold allowed
    rw [push_all hr he]
    exact ⟨fun haz => by rw [haz,mul_zero],fun haz => hc.mul_right_inj.mp (by rw [haz,mul_zero])⟩

theorem global_period {p : ℚ} (s : ℚ) {t c : Box ι} {n : ℕ}
    (hl : tᵀ*t=1) (hr : t*tᵀ=1) (hn : Odd n) (ht : t^n=1)
    (hp : p ≠ 0) (hc : IsUnit c) :
    let v := rowWeight p t
    let u := leg p s t
    allowed p s t v (-u) 0 ∧
    (allowed p s tᵀ (c*v) (c*(-u)) 0 ↔ concert p s t c) ∧
    (concert p s t c → ∀ i : ℕ, c*t^i=t^i*c ↔ t^i=1) := by
  intro v u
  have he := exact_circle hl hr hn ht hp hc
  refine ⟨test_source p s hl hr, (test_target hp s t c).trans
    (he.1.trans (concert_iff hl hr hn ht hp hc).symm),fun h => ?_⟩
  exact he.2 (he.1.mpr ((concert_iff hl hr hn ht hp hc).mp h))

end
end FieldShape
