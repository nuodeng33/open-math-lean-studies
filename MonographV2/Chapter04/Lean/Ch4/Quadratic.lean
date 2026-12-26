import PairC.Main

/-! Univariate quadratic tests for the explicit finite C trial. Singular
leading coefficients are handled without dividing by them. -/
namespace MultiplicationBudget.PairDecision
noncomputable section

structure Quad where
  a : ℝ
  b : ℝ
  c : ℝ

def Quad.value (Q : Quad) (x : ℝ) : ℝ := Q.a*x^2 + Q.b*x + Q.c

def Quad.disc (Q : Quad) := Q.b^2-4*Q.a*Q.c

def Quad.realTest (Q : Quad) : Prop :=
  (Q.a = 0 ∧ (Q.b ≠ 0 ∨ Q.c = 0)) ∨ (Q.a ≠ 0 ∧ 0 ≤ Q.disc)

def Quad.positiveTest (Q : Quad) : Prop :=
  (Q.a = 0 ∧ ((Q.b = 0 ∧ Q.c = 0) ∨ Q.b*Q.c < 0)) ∨
    (Q.a ≠ 0 ∧ 0 ≤ Q.disc ∧ (Q.a*Q.b < 0 ∨ Q.a*Q.c < 0))

variable {Q : Quad} {x : ℝ}

lemma disc_nonnegative (h : Q.value x = 0) : 0 ≤ Q.disc := by
  rw [show Q.disc = (2*Q.a*x+Q.b)^2 by
    unfold Quad.disc
    unfold Quad.value at h
    linear_combination -4*Q.a*h]
  exact sq_nonneg _

lemma split_quad (ha : Q.a ≠ 0) (hd : 0 ≤ Q.disc) :
    ∃ u v : ℝ, Q.value u = 0 ∧ Q.value v = 0 ∧
      Q.a^2*(u+v) = -(Q.a*Q.b) ∧ Q.a^2*(u*v) = Q.a*Q.c := by
  have he : (Real.sqrt Q.disc)^2 = Q.b^2-4*Q.a*Q.c := Real.sq_sqrt hd
  refine ⟨(-Q.b+Real.sqrt Q.disc)/(2*Q.a),(-Q.b-Real.sqrt Q.disc)/(2*Q.a),?_,?_,?_,?_⟩
  · unfold Quad.value
    field_simp
    nlinarith only [he]
  · unfold Quad.value
    field_simp
    nlinarith only [he]
  · field_simp;ring
  field_simp
  nlinarith only [he]

theorem realTest_iff : Q.realTest ↔ ∃ x, Q.value x = 0 := by
  constructor
  · rintro (⟨ha,hb|hc⟩|⟨ha,hd⟩)
    · exact ⟨-Q.c/Q.b,by rw [Quad.value,ha,zero_mul,zero_add,mul_div_cancel₀ _ hb,neg_add_cancel]⟩
    · exact ⟨0,by simp [Quad.value,hc]⟩
    obtain ⟨u,_,hu,_⟩ := split_quad ha hd
    exact ⟨u,hu⟩
  rintro ⟨x,hx⟩
  by_cases ha : Q.a = 0
  · left
    refine ⟨ha,or_iff_not_imp_left.mpr ?_⟩
    intro hb
    simpa [Quad.value,ha,not_ne_iff.mp hb] using hx
  exact Or.inr ⟨ha,disc_nonnegative hx⟩

theorem positiveTest_iff : Q.positiveTest ↔ ∃ x, 0 < x ∧ Q.value x = 0 := by
  constructor
  · rintro (⟨ha,⟨hb,hc⟩|hn⟩|⟨ha,hd,h⟩)
    · exact ⟨1,zero_lt_one,by simp [Quad.value,ha,hb,hc]⟩
    · have hb : Q.b ≠ 0 := left_ne_zero_of_mul hn.ne
      refine ⟨-Q.c/Q.b,?_,by rw [Quad.value,ha,zero_mul,zero_add,mul_div_cancel₀ _ hb,neg_add_cancel]⟩
      apply pos_of_mul_pos_right _ (sq_nonneg Q.b)
      rw [sq,mul_assoc,mul_div_cancel₀ _ hb,mul_neg,neg_pos]
      exact hn
    obtain ⟨u,v,hu,hv,h₁,h₂⟩ := split_quad ha hd
    by_cases h₃ : 0 < u
    · exact ⟨u,h₃,hu⟩
    refine ⟨v,?_,hv⟩
    by_contra! h₄
    have h₅ := le_of_not_gt h₃
    rcases h with h|h
    · have hn := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg Q.a) (add_nonpos h₅ h₄)
      exact (not_lt.mpr hn) (h₁.symm ▸ neg_pos.mpr h)
    have hn := mul_nonneg (sq_nonneg Q.a) (mul_nonneg_of_nonpos_of_nonpos h₅ h₄)
    exact (not_lt.mpr hn) (h₂.symm ▸ h)
  rintro ⟨x,hx,he⟩
  by_cases ha : Q.a = 0
  · left
    refine ⟨ha,?_⟩
    simp only [Quad.value,ha,zero_mul,zero_add] at he
    by_cases hb : Q.b = 0
    · exact Or.inl ⟨hb,by simpa [hb] using he⟩
    right
    have hc : Q.c = -(Q.b*x) := by linarith only [he]
    rw [hc,mul_neg,←mul_assoc,←sq,neg_lt_zero]
    exact mul_pos (sq_pos_of_ne_zero hb) hx
  refine Or.inr ⟨ha,disc_nonnegative he,?_⟩
  by_contra! hh
  have hp := mul_pos (sq_pos_of_ne_zero ha) (sq_pos_of_pos hx)
  have hn := add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg hp (mul_nonneg hh.1 hx.le)) hh.2
  unfold Quad.value at he
  nlinarith only [hn,congrArg (fun t => Q.a*t) he]

variable {ι : Type} (q : ι → Quad)

def ratio (b c : ℝ) := b ≠ 0 ∧
  ∀ i, (q i).a*c^2 - (q i).b*b*c + (q i).c*b^2 = 0

def linB (i j : ι) := (q i).a*(q j).b - (q j).a*(q i).b
def linC (i j : ι) := (q i).a*(q j).c - (q j).a*(q i).c

def commonTest : Prop :=
  (∀ i, (q i).a = 0 ∧ (q i).b = 0 ∧ (q i).c = 0) ∨
  (∃ i, (q i).a = 0 ∧ ratio q (q i).b (q i).c) ∨
  (∃ i j, ratio q (linB q i j) (linC q i j)) ∨
  (∃ i, (q i).a ≠ 0 ∧ (q i).realTest ∧ ∀ j, linB q i j = 0 ∧ linC q i j = 0)

lemma ratio_solution {b c : ℝ} (h : ratio q b c) : ∀ i, (q i).value (-c/b) = 0 := by
  intro i
  obtain ⟨hb,he⟩ := h
  unfold Quad.value
  field_simp
  linear_combination he i

lemma ratio_of_solution {b c x : ℝ} (hb : b ≠ 0)
    (hc : b*x+c = 0) (hx : ∀ i, (q i).value x = 0) : ratio q b c := by
  refine ⟨hb,?_⟩
  intro i
  have hi := hx i
  unfold Quad.value at hi
  rw [show c = -(b*x) by linarith only [hc]]
  linear_combination b^2*hi

lemma difference (i j : ι) (x : ℝ) :
    (q i).a*(q j).value x - (q j).a*(q i).value x = linB q i j*x + linC q i j := by
  unfold Quad.value linB linC
  ring

theorem commonTest_iff : commonTest q ↔ ∃ x : ℝ, ∀ i, (q i).value x = 0 := by
  constructor
  · rintro (h | ⟨i,_,h⟩ | ⟨i,j,h⟩ | ⟨i,ha,hr,h⟩)
    · exact ⟨0,fun i => by simp [Quad.value,(h i).2.2]⟩
    · exact ⟨_,ratio_solution q h⟩
    · exact ⟨_,ratio_solution q h⟩
    obtain ⟨x,hx⟩ := realTest_iff.mp hr
    refine ⟨x,?_⟩
    intro j
    have he := difference q i j x
    rw [hx,(h j).1,(h j).2,mul_zero,sub_zero,zero_mul,add_zero] at he
    exact (mul_eq_zero.mp he).resolve_left ha
  rintro ⟨x,hx⟩
  by_cases ht : ∀ i, (q i).a = 0
  · by_cases hu : ∀ i, (q i).b = 0
    · exact Or.inl (fun i => ⟨ht i,hu i,by simpa [Quad.value,ht i,hu i] using hx i⟩)
    obtain ⟨i,hi⟩ := not_forall.mp hu
    exact Or.inr (Or.inl ⟨i,ht i,ratio_of_solution q hi (by
      simpa only [Quad.value,ht i,zero_mul,zero_add] using hx i) hx⟩)
  obtain ⟨i,hi⟩ := not_forall.mp ht
  have hp (j : ι) : linB q i j*x + linC q i j = 0 := by
    rw [←difference,hx,hx,mul_zero,mul_zero,sub_zero]
  right;right
  by_cases hu : ∀ j, linB q i j = 0
  · exact Or.inr ⟨i,hi,realTest_iff.mpr ⟨x,hx i⟩,fun j =>
      ⟨hu j,by simpa [hu j] using hp j⟩⟩
  obtain ⟨j,hj⟩ := not_forall.mp hu
  exact Or.inl ⟨i,j,ratio_of_solution q hj (hp j) hx⟩

#print axioms Quad
#print axioms Quad.value
#print axioms Quad.disc
#print axioms Quad.realTest
#print axioms Quad.positiveTest
#print axioms disc_nonnegative
#print axioms split_quad
#print axioms realTest_iff
#print axioms positiveTest_iff
#print axioms ratio
#print axioms linB
#print axioms linC
#print axioms commonTest
#print axioms ratio_solution
#print axioms ratio_of_solution
#print axioms difference
#print axioms commonTest_iff
end
end MultiplicationBudget.PairDecision
