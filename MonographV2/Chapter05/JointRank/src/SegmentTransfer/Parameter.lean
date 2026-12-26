import SegmentTransfer.Pieces

/-! Polynomial specialization of every separate coefficient map. -/

namespace MultiplicationBudget.BudgetAsymptotics.SegmentTransfer.RankLift
open Polynomial Circuit Segment TemplateCore TemplateVerify
noncomputable section

variable {m : ℕ} {i : Fin 8} {spec : TemplateSpec}

namespace Dep

lemma theta_poly (l : ℕ) : Dep (fun x => theta (x 0) (x 1) l) :=
  ((scalar 0).mul (.const (2 ^ l : ℝ))).add (scalar 1)

lemma mv {σ : Type*} {f : AB → ℝ} (h : Dep f) :
    Dep (fun x => (MvPolynomial.C (f x) : Param σ)) := by
  exact h.apply_linear _ (map_add MvPolynomial.C) (fun r a => by
    rw [smul_eq_mul, map_mul, Algebra.smul_def]
    rfl)

lemma fixed {σ : Type*} {f : AB → ℝ[X]} (h : Dep f) :
    Dep (fun x => liftP (σ := σ) (f x)) := by
  refine h.apply_linear (liftP (σ := σ)) (fun _ _ => Polynomial.map_add _) ?_
  intro r p
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro j
  simp only [liftP, coeff_map, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, map_mul]
  rw [Algebra.smul_def]; rfl

lemma psmul {σ : Type*} (q : Param σ) {f : AB → (Param σ)[X]} (h : Dep f) :
    Dep (fun x => q • f x) :=
  h.apply_linear _ (fun _ _ => smul_add _ _ _) (fun _ _ => smul_comm _ _ _)

lemma branch {E : Type*} [AddCommGroup E] [Module ℝ E] {p : Prop} [Decidable p]
    {f : AB → p → E} {g : AB → ¬ p → E}
    (h : ∀ hp, Dep (fun x => f x hp)) (k : ∀ hp, Dep (fun x => g x hp)) :
    Dep (fun x => if hp : p then f x hp else g x hp) := by
  by_cases hp : p
  · simp only [hp, ↓reduceDIte]; exact h hp
  · simp only [hp, ↓reduceDIte]; exact k hp

lemma select {E : Type*} [AddCommGroup E] [Module ℝ E] {p : Prop} [Decidable p]
    {f g : AB → E} (h : p → Dep f) (k : ¬p → Dep g) :
    Dep (fun x => if p then f x else g x) := by
  by_cases hp : p
  · simp only [hp, ↓reduceIte]; exact h hp
  · simp only [hp, ↓reduceIte]; exact k hp

lemma corr {σ : Type*} (ε : Param σ) {A D F G : AB → (Param σ)[X]}
    (hA : Dep A) (hD : Dep D) (hF : Dep F) (hG : Dep G) :
    Dep (fun x => corrected ε (A x) (D x) (F x) (G x)) :=
  ((hA.mul hF).add (hD.mul hG)).add (psmul ε (hF.mul hG))

end Dep

lemma dep_tmplA (m : ℕ) (i : Fin 8) (spec : TemplateSpec) (l k : ℕ) :
    Dep (fun x => tmplA m i spec (x 0) (x 1) l k) :=
  ((Dep.theta_poly l).cnst.mul (.const _)).add
    (((Dep.const (1 : ℝ)).sub (.theta_poly l)).cnst.mul (.const _))

lemma dep_tmplD (m : ℕ) (i : Fin 8) (spec : TemplateSpec) (l k : ℕ) :
    Dep (fun x => tmplD m i spec (x 0) (x 1) l k) :=
  ((Dep.theta_poly l).cnst.mul (.const _)).add
    (((Dep.const (1 : ℝ)).sub (.theta_poly l)).cnst.mul (.const _))

lemma dep_layerA (m : ℕ) (i : Fin 8) (k : ℕ) (c : Fin (S m)) (l : ℕ) :
    Dep (fun x => layerA m i (x 0) (x 1) k c l) := by
  unfold layerA
  apply Dep.select
  · intro _
    exact ((Dep.theta_poly l).cnst.mul (.const _)).add
      (((Dep.const (1 : ℝ)).sub (.theta_poly l)).cnst.mul (.const _))
  · intro _; exact .const _

lemma dep_layerD (m : ℕ) (i : Fin 8) (k : ℕ) (c : Fin (S m)) (l : ℕ) :
    Dep (fun x => layerD m i (x 0) (x 1) k c l) := by
  unfold layerD
  apply Dep.select
  · intro _
    exact ((Dep.const (1 : ℝ)).sub (.theta_poly l)).cnst.mul (.const _)
  · intro _
    exact ((Dep.theta_poly l).cnst.mul (.const _)).add
      (((Dep.const (1 : ℝ)).sub (.theta_poly l)).cnst.mul (.const _))

set_option maxHeartbeats 1500000 in
lemma dep_tmplReg (m : ℕ) (i : Fin 8) (spec : TemplateSpec) (j : ℕ)
    (l : Fin (M m i)) (u : Fin (J m i)) :
    Dep (fun x => tmplReg m i spec (x 0) (x 1) j l u) := by
  induction j using Nat.strong_induction_on generalizing l u with
  | ind j ih =>
    unfold tmplReg
    apply Dep.select
    · intro _; exact .const _
    intro _
    apply Dep.branch
    · intro hk
      apply Dep.corr
      · exact (dep_tmplA _ _ _ _ _).fixed
      · exact (dep_tmplD _ _ _ _ _).fixed
      all_goals
        apply Dep.add
        · apply Dep.add
          all_goals
            apply Dep.sum
            intro t _
            apply Dep.branch
            · intro ht
              apply Dep.mul
              · apply Dep.cnst
                apply Dep.mv
                apply Dep.mul
                · first | exact Dep.theta_poly _ | exact (Dep.const _).sub (.theta_poly _)
                · exact .const _
              · exact ih _ ht _ _
            · intro _; exact .const _
        · apply Dep.sum
          intro t _
          apply Dep.branch
          · intro ht
            apply Dep.sum
            intro l' _
            apply Dep.sum
            intro u' _
            exact Dep.psmul _ (ih _ ht.2 _ _)
          · intro _; exact .const _
    · intro _; exact .const _

set_option maxHeartbeats 2000000 in
lemma dep_chainReg (m : ℕ) (i : Fin 8) (spec : TemplateSpec) (k : ℕ)
    (c : Fin (S m)) (l : Fin (M m i)) :
    Dep (fun x => chainReg m i spec (x 0) (x 1) k c l) := by
  induction k using Nat.strong_induction_on generalizing c l with
  | ind k ih =>
    cases k with
    | zero =>
      unfold chainReg
      apply Dep.branch
      · intro _; exact dep_tmplReg _ _ _ _ _ _
      · intro _; exact .const _
    | succ k =>
      unfold chainReg
      apply Dep.branch
      · intro hk
        apply Dep.corr
        · exact (dep_layerA _ _ _ _ _).fixed
        · exact (dep_layerD _ _ _ _ _).fixed
        all_goals
          repeat' first
            | exact Dep.const _
            | exact dep_tmplReg _ _ _ _ _ _
            | exact Dep.theta_poly _
            | exact (Dep.const (1 : ℝ)).sub (.theta_poly _)
            | (apply Dep.select <;> intro hp)
            | (apply Dep.branch <;> intro hp)
            | apply Dep.add
            | (apply Dep.sum; intro j hj)
            | apply Dep.psmul
            | apply Dep.cnst
            | apply Dep.mv
            | apply Dep.mul
            | (apply ih; omega)
      · intro _; exact .const _

lemma dep_allReg (m : ℕ) (i : Fin 8) (spec : TemplateSpec) (r : ℕ) :
    Dep (fun x => allReg m i spec (x 0) (x 1) r) := by
  unfold allReg
  repeat' first
    | exact Dep.const _
    | exact dep_tmplReg _ _ _ _ _ _
    | exact dep_chainReg _ _ _ _ _ _
    | (apply Dep.select <;> intro hp)
    | (apply Dep.branch <;> intro hp)

lemma dep_readF (m : ℕ) (i : Fin 8) (spec : TemplateSpec) (k : ℕ)
    (c : Fin (S m)) (l : Fin (M m i)) :
    Dep (fun x => readF m i spec (x 0) (x 1) k c l) := by
  unfold readF tmRead
  repeat' first
    | exact Dep.const _
    | exact dep_tmplReg _ _ _ _ _ _
    | exact dep_allReg _ _ _ _
    | (apply Dep.select <;> intro hp)
    | (apply Dep.branch <;> intro hp)
    | (apply Dep.sum; intro j hj)
    | apply Dep.psmul

lemma dep_readG (m : ℕ) (i : Fin 8) (spec : TemplateSpec) (k : ℕ)
    (c : Fin (S m)) (l : Fin (M m i)) :
    Dep (fun x => readG m i spec (x 0) (x 1) k c l) := by
  unfold readG
  repeat' first
    | exact Dep.const _
    | exact dep_allReg _ _ _ _
    | (apply Dep.select <;> intro hp)
    | (apply Dep.branch <;> intro hp)
    | (apply Dep.sum; intro j hj)
    | apply Dep.psmul

lemma dep_raw (m : ℕ) (i : Fin 8) (spec : TemplateSpec) (l : Fin (M m i)) (s : Side m) :
    Dep (fun x => raw m i spec (x 0) (x 1) l s) := by
  rcases s with ⟨c,t⟩|c
  · unfold raw piece headPart
    apply Dep.add
    · apply Dep.add
      · apply Dep.select
        · intro _; exact dep_chainReg _ _ _ _ _ _
        · intro _; exact (dep_layerD _ _ _ _ _).fixed.mul (dep_readG _ _ _ _ _ _)
      · exact dep_readF _ _ _ _ _ _
    · exact .const _
  · unfold raw freeSide
    apply Dep.add
    · apply Dep.sum
      intro r _
      exact Dep.psmul _ (dep_allReg _ _ _ _)
    · exact .const _

end
end MultiplicationBudget.BudgetAsymptotics.SegmentTransfer.RankLift
