import MirrorTable

noncomputable section
namespace ProjectSign
variable {K G M : Type} [Field K] [CharZero K] [Group G] [Fintype G] [Monoid M]

variable {ι : Type} [DecidableEq ι] [Fintype ι]
open scoped Classical in
def vol (ι K : Type) [Fintype ι] [DecidableEq ι] [Field K] : Table ι K :=
   fun a => if h : Function.Bijective a then sgn K (Equiv.ofBijective a h) else 0

omit [CharZero K] in
theorem valuePerm (p : Equiv.Perm ι) : vol ι K p = sgn K p := by
  unfold vol
  rw [dite_eq_left p.bijective]
  exact congrArg (sgn K) (Equiv.ext fun _ => rfl)

omit [CharZero K] in
theorem valueId : vol ι K id = 1 := by
  change vol ι K (1 : Equiv.Perm ι) = 1
  rw [valuePerm]
  simp [sgn]

omit [CharZero K] in
theorem valueBad {a : ι → ι} (h : ¬ Function.Bijective a) : vol ι K a = 0 := by
  unfold vol
  rw [dite_eq_right h]

omit [CharZero K] in
theorem volIdent (p : Equiv.Perm ι) (a : ι → ι) :
    vol ι K (a ∘ p) = sgn K p * vol ι K a := by
  by_cases h : Function.Bijective a
  · let q := Equiv.ofBijective a h
    change vol ι K (q*p : Equiv.Perm ι) = sgn K p * vol ι K q
    rw [valuePerm,valuePerm,sgn_mul,mul_comm]
  · have hn : ¬Function.Bijective (a ∘ p) := by
      intro hh
      exact h (by simpa only [Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id]
          using hh.comp p.symm.bijective)
    rw [valueBad hn,valueBad h,mul_zero]

theorem zeroOnRepeat {v : Table ι K}
    (h : ∀ (p : Equiv.Perm ι) (a : ι → ι), v (a ∘ p) = sgn K p * v a)
    {a : ι → ι} (ha : ¬Function.Bijective a) : v a = 0 := by
  have hi : ¬Function.Injective a := fun hi => ha (Finite.injective_iff_bijective.mp hi)
  unfold Function.Injective at hi
  push Not at hi
  obtain ⟨i,j,he,hij⟩ := hi
  have hx : a ∘ (Equiv.swap i j) = a := by
    funext k
    by_cases h₁ : k = i
    · simp [h₁,he]
    by_cases h₂ : k = j
    · simp [h₂,he]
    rw [Function.comp_apply,Equiv.swap_apply_of_ne_of_ne h₁ h₂]
  have ht : sgn K (Equiv.swap i j) = -1 := by
    simp [sgn,Equiv.Perm.sign_swap hij]
  have hh := h (Equiv.swap i j) a
  rw [hx,ht,neg_one_mul] at hh
  have hv : (2:K) * v a = 0 := by rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp hh
  exact (mul_eq_zero.mp hv).resolve_left two_ne_zero

theorem scalarOnly {v : Table ι K}
    (h : ∀ (p : Equiv.Perm ι) (a : ι → ι), v (a ∘ p) = sgn K p * v a) :
    v = v id • vol ι K := by
  funext a
  change v a = v id * vol ι K a
  by_cases ha : Function.Bijective a
  · let p := Equiv.ofBijective a ha
    change v p = v id * vol ι K p
    rw [valuePerm,mul_comm]
    exact h p id
  · rw [zeroOnRepeat h ha,valueBad ha,mul_zero]


end ProjectSign
