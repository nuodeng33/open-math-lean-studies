import FirstOpen019

/-! The coefficient of h in the leading equation may vanish.
    Splitting that locus avoids inverting either f or this coefficient
    without a hypothesis. All tests are over extension fields. -/
namespace MultiplicationBudget.BReflection.TransferWide.System019.Cut
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 25000
variable {K : Type} [Field K]

def coeffH (d x : K) := 22*d + 11*x + 25
def restE (d x : K) := 4*d^2 + 4*d*x + 14*d + 11*x^2 + 7*x + 12

def openF (w : Fin 4 → K) : Fin 5 → K :=
  ![w 0,w 1,w 2,w 3,-(coeffH (w 0) (w 1)*w 3 + restE (w 0) (w 1))/(11*w 2)]

def openH (w : Fin 3 → K) : Fin 5 → K :=
  ![w 0,w 1,0,-restE (w 0) (w 1)/coeffH (w 0) (w 1),w 2]

def cornerH (w : Fin 3 → K) : Fin 5 → K :=
  ![15*w 0+20,w 0,0,w 1,w 2]

def reducedTest (a : Fin 5 → K) : Prop :=
  let z := fromFive a
  z 1 ≠ 0 ∧ D z ≠ 0 ∧ checked z (z 9) (slope z) 2

def FourOrFewer (K : Type) [Field K] : Prop :=
  (∃ w : Fin 4 → K, w 2 ≠ 0 ∧ reducedTest (openF w)) ∨
  (∃ w : Fin 3 → K, coeffH (w 0) (w 1) ≠ 0 ∧ reducedTest (openH w)) ∨
  (∃ w : Fin 3 → K, w 0 ^ 2 = 3 ∧ reducedTest (cornerH w))

theorem first_relation (a : Fin 5 → K) :
    E (fromFive a) = coeffH (a 0) (a 1) * a 3 + restE (a 0) (a 1) + 11*a 2*a 4 := by
  change 22*a 0*a 3 + 11*a 1*a 3 + 25*a 3 + 4*a 0^2 + 4*a 0*a 1 + 14*a 0 +
    11*a 2*a 4 + 11*a 1^2 + 7*a 1 + 12 = _
  unfold coeffH restE
  ring

theorem separate_E (a : Fin 5 → K) :
    FiveTest a ↔ E (fromFive a) = 0 ∧ reducedTest a := by
  unfold FiveTest reducedTest
  exact ⟨fun h => ⟨h.2.2.1,h.1,h.2.1,h.2.2.2⟩,fun h => ⟨h.2.1,h.2.2.1,h.1,h.2.2.2⟩⟩

variable [CharP K 31]

private lemma eleven : (11:K) ≠ 0 := by
  have hp : (31:K)=0 := by simpa using CharP.cast_eq_zero K 31
  intro he
  have : (1:K) = 0 := by linear_combination 17*he-6*hp
  exact one_ne_zero this

theorem coeff_zero (d x : K) : coeffH d x = 0 ↔ d = 15*x+20 := by
  have hp : (31:K)=0 := by simpa using CharP.cast_eq_zero K 31
  unfold coeffH
  constructor
  · intro h
    linear_combination 24*h-(17*d+9*x+20)*hp
  · intro h
    rw [h]
    linear_combination (11*x+15)*hp

theorem corner_relation (x : K) : restE (15*x+20) x = 0 ↔ x^2 = 3 := by
  have hp : (31:K)=0 := by simpa using CharP.cast_eq_zero K 31
  unfold restE
  constructor
  · intro h
    have q : 10*x^2+1 = 0 := by linear_combination h-(31*x^2+87*x+61)*hp
    linear_combination (x^2)*hp-3*q
  · intro h
    linear_combination 10*h+(31*x^2+87*x+62)*hp

theorem test_four :
    (∃ a : Fin 5 → K, FiveTest a) ↔ FourOrFewer K := by
  constructor
  · rintro ⟨a,ha⟩
    obtain ⟨he,h⟩ := (separate_E a).mp ha
    rw [first_relation] at he
    by_cases hf : a 2 = 0
    · rw [hf,mul_zero,zero_mul,add_zero] at he
      by_cases hh : coeffH (a 0) (a 1) = 0
      · rw [hh,zero_mul,zero_add] at he
        have hd := (coeff_zero _ _).mp hh
        rw [hd] at he
        have eq : cornerH ![a 1,a 3,a 4] = a := by
          funext i
          fin_cases i <;> simp [cornerH,hd,hf]
        exact Or.inr (Or.inr ⟨![a 1,a 3,a 4],(corner_relation _).mp he,by rw [eq]; exact h⟩)
      have u : -(restE (a 0) (a 1))/coeffH (a 0) (a 1) = a 3 := by
        rw [div_eq_iff hh]
        linear_combination -he
      have eq : openH ![a 0,a 1,a 4] = a := by
        funext i
        fin_cases i <;> simp [openH,hf,u]
      exact Or.inr (Or.inl ⟨![a 0,a 1,a 4],hh,by rw [eq]; exact h⟩)
    have u : -(coeffH (a 0) (a 1)*a 3 + restE (a 0) (a 1))/(11*a 2) = a 4 := by
      rw [div_eq_iff (mul_ne_zero eleven hf)]
      linear_combination -he
    have eq : openF ![a 0,a 1,a 2,a 3] = a := by
      funext i
      fin_cases i <;> first | rfl | exact u
    exact Or.inl ⟨![a 0,a 1,a 2,a 3],hf,by rw [eq]; exact h⟩
  · rintro (⟨w,hf,h⟩|⟨w,hh,h⟩|⟨w,hx,h⟩)
    · refine ⟨openF w,(separate_E _).mpr ⟨?_,h⟩⟩
      rw [first_relation]
      change coeffH (w 0) (w 1)*w 3 + restE (w 0) (w 1) +
        11*w 2*(-(coeffH (w 0) (w 1)*w 3 + restE (w 0) (w 1))/(11*w 2)) = 0
      rw [mul_div_cancel₀ _ (mul_ne_zero eleven hf),add_neg_cancel]
    · refine ⟨openH w,(separate_E _).mpr ⟨?_,h⟩⟩
      rw [first_relation]
      change coeffH (w 0) (w 1)*(-restE (w 0) (w 1)/coeffH (w 0) (w 1)) +
        restE (w 0) (w 1) + 11*0*w 2 = 0
      rw [mul_div_cancel₀ _ hh,neg_add_cancel,mul_zero,zero_mul,add_zero]
    · refine ⟨cornerH w,(separate_E _).mpr ⟨?_,h⟩⟩
      rw [first_relation]
      change coeffH (15*w 0+20) (w 0)*w 1 + restE (15*w 0+20) (w 0) + 11*0*w 2 = 0
      rw [(coeff_zero _ _).mpr rfl,(corner_relation _).mpr hx]
      ring

theorem four_criterion :
    (1:Poly) ∈ ideal ↔ ∀ (F : Type) [Field F] [CharP F 31] [Algebra (ZMod 31) F],
      (∀ z : ℕ → F, equations z → z 1 ≠ 0 ∧ D z ≠ 0) ∧ ¬ FourOrFewer F := by
  rw [five_criterion]
  constructor
  · intro h F _ _ _
    exact ⟨(h F).1,fun z => (h F).2 (test_four.mpr z)⟩
  · intro h F _ _ _
    exact ⟨(h F).1,fun z => (h F).2 (test_four.mp z)⟩

#print axioms first_relation
#print axioms coeff_zero
#print axioms corner_relation
#print axioms test_four
#print axioms four_criterion
end
end MultiplicationBudget.BReflection.TransferWide.System019.Cut
