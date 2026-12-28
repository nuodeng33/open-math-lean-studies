module
public import RollingFourier.ActualGate
public import RollingFourier.Multiplicity

@[expose] public section
namespace MultiplicationBudget.RollingFourier
open Finset MeasureTheory OriginalOuter CutRanks Variations Specialization ProjectiveSections LocalFlags
noncomputable section
variable {A B : Type} [Fintype A] [Fintype B]
  [MeasurableSpace A] [MeasurableSpace B] [MeasurableSingletonClass A] [MeasurableSingletonClass B]

open Classical in
lemma law_event_probability {X : Type} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (w : X → ℝ) (hw : ∀ a, 0 ≤ w a) (hm : ∑ a, w a=1) (E : Set X) :
    (lawPMF w hw hm).toMeasure.real E = ∑ a, if a∈E then w a else 0 := by
  classical
  have H := law_integral w hw hm (E.indicator (fun _ => (1:ℝ)))
  rw [integral_indicator_const _ (Set.toFinite _).measurableSet,smul_eq_mul,mul_one] at H
  rw [H]
  apply sum_congr rfl
  intro a _
  by_cases h : a∈E <;> simp [Set.indicator,h]

lemma natImage_mem (S : Finset ℕ) (x : ℕ) :
    ((x:ℤ)∈S.image (fun i : ℕ => (i:ℤ))) ↔ x∈S := by
  constructor
  · intro h
    obtain ⟨y,hy,he⟩ := mem_image.1 h
    have H : y=x := by exact_mod_cast he
    rwa [H] at hy
  · intro h
    exact mem_image.2 ⟨x,h,rfl⟩

variable {K : Type} [Field K] [CharZero K]

theorem actual_gate_rejection_mass {P : Route K} {i : ℕ} {D : Finset ℕ}
    (g : GatePlan P i D) (w : A → ℝ) (x : A → ℕ) (v : B → ℝ) (y : B → ℕ)
    (hw : ∀ a, 0 ≤ w a) (hm : ∑ a, w a=1) (hv : ∀ b, 0 ≤ v b) (hvm : ∑ b, v b=1)
    (hx : ∀ a, x a∈positive D (threshold g.a g.b g.z))
    (hy : ∀ b, y b∈positive D (threshold g.a g.b g.z))
    (C W s : ℝ) (hC : 0 ≤ C) (hW : 0<W)
    (hsmall₁ : ∀ U, U.card≤g.p → setMass w (fun a => (x a:ℤ)) U≤C*((U.card:ℝ)+s)/W)
    (hsmall₂ : ∀ U, U.card≤g.q → setMass v (fun b => (y b:ℤ)) U≤C*((U.card:ℝ)+s)/W) :
    (lawPMF (prodWeight w v) (fun a => mul_nonneg (hw a.1) (hv a.2)) (prodWeight_total w v hm hvm)).toMeasure.real
      {a : A×B | ¬ (x a.1∈g.F ∧ y a.2∈g.G (x a.1))} ≤
      C*(((P.loss ⊤ i-charge D g.a g.b g.z:ℕ):ℝ)+2*s)/W := by
  classical
  let Q := positive D (threshold g.a g.b g.z)
  let F := (Q \ g.F).image (fun n : ℕ => (n:ℤ))
  let G : ℤ → Finset ℤ := fun a => if a.toNat∈g.F then
      (Q \ g.G a.toNat).image (fun n : ℕ => (n:ℤ)) else ∅
  obtain ⟨hF,hG,hbudget⟩ := gate_plan_exclusions g
  have hF' : F.card≤g.p := card_image_le.trans hF
  have hG' (a : ℤ) : (G a).card≤g.q := by
    dsimp [G]
    split
    · exact card_image_le.trans (hG _ (by assumption))
    · simp
  have hEq (a : A×B) : (¬ (x a.1∈g.F ∧ y a.2∈g.G (x a.1))) ↔
      (x a.1:ℤ)∈F ∨ (y a.2:ℤ)∈G (x a.1:ℤ) := by
    by_cases H : x a.1∈g.F
    · simp [F,G,Q,H,hx a.1,hy a.2]
    · simp [F,G,Q,H,hx a.1]
  erw [law_event_probability]
  simp_rw [Set.mem_ofPred_eq,hEq]
  exact forbidden_pair_smallset w (fun a => (x a:ℤ)) v (fun b => (y b:ℤ)) F G g.p g.q
    (P.loss ⊤ i-charge D g.a g.b g.z) C W s hw hm hv hvm hC hW hbudget hF' hG' hsmall₁ hsmall₂
end
end MultiplicationBudget.RollingFourier
