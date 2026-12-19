module

public import QEIsolate
public import QETests

@[expose] public section
noncomputable section
open Set MeasureTheory SignType
open scoped Classical RealInnerProductSpace
open MAIS.PolynomialBranches MAIS.RealQuantifierElimination
open MvPolynomial
namespace Dictionary.QE
variable {A I J : Type} {m n : ℕ}

/-- Eliminate the input names while keeping the cost as the sole free coordinate. -/
def bindData [Fintype I] (c : I → Name) (f : Formula (Unit ⊕ I)) : SignTree Unit Bool :=
  (existsVec (.and (.allFinite fun i => (c i).test (bound i))
    (f.rename Sum.swap))).eliminate

lemma bind_iff [Fintype I] {c : I → Name} {x : I → ℝ}
    (hc : ∀ i, (c i).Names (x i)) (f : Formula (Unit ⊕ I)) (r : ℝ) :
    (bindData c f).run (fun _ => r) = true ↔ f.eliminate.run (Sum.elim (fun _ => r) x) = true := by
  simp only [bindData,Formula.eliminate_correct,existsVec_iff,Formula.Holds,Formula.holds_allFinite,
    Name.test_iff,bound_eval,Formula.holds_rename]
  have he : (Sum.elim x (fun _ : Unit => r)) ∘ Sum.swap = Sum.elim (fun _ => r) x := by
    funext i; cases i <;> rfl
  constructor
  · rintro ⟨v,hv,h⟩
    have h' : v = x := funext fun i => ((hc i).2 _).mp (hv i)
    rwa [h',he] at h
  exact fun h => ⟨x,fun i => ((hc i).2 _).mpr rfl,by rwa [he]⟩

variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] (Y : A → R n)
   (ν : Measure A) [IsFiniteMeasure ν] (V : Dict (R n) m) {lam : ℝ} (ε δ : ℝ)

theorem finite_decisions (hl : 0 < lam) (c : Input A n m → Name)
    (hc : ∀ i, (c i).Names (pack Y ν V lam ε δ i)) :
    (decideNamed c (allRecover A n m) = true ↔ ∀ U, Optimal lam (ν.map Y) U →
      Recovers V U ε) ∧
    (decideNamed c (allMerge A n m) = true ↔ ∀ U, Optimal lam (ν.map Y) U →
      LiveMerge lam (ν.map Y) V U ε δ) := by
  rw [decide_named hc,decide_named hc,← Formula.eliminate_correct,← Formula.eliminate_correct
    (allMerge A n m),recovery_region Y ν V ε δ hl,merge_region Y ν V ε δ hl]
  exact ⟨Iff.rfl,Iff.rfl⟩

theorem algebraic_minimum (hl : 0 < lam) (c : Input A n m → Name)
    (hc : ∀ i, (c i).Names (pack Y ν V lam ε δ i)) :
    let t := bindData c (attained A n m)
    ∃ U : Dict (R n) m, Optimal lam (ν.map Y) U ∧
      roots t = {objective lam (ν.map Y) U} ∧
      IsAlgebraic ℚ (objective lam (ν.map Y) U) ∧
      (∃ d : Name, accepts t d = true) ∧
      (∀ d : Name, accepts t d = true ↔ d.Names (objective lam (ν.map Y) U)) := by
  obtain ⟨U,_,hU⟩ := isCompact_univ.exists_isMinOn (show (univ : Set (Dict (R n) m)).Nonempty from
    ⟨V,mem_univ _⟩) (continuous_objective hl (discrete_moment Y ν)).continuousOn
  have hu : Optimal lam (ν.map Y) U := fun W => isMinOn_iff.mp hU W (mem_univ W)
  let t := bindData c (attained A n m)
  have ht (r : ℝ) : t.run (fun _ => r) = true ↔ r = objective lam (ν.map Y) U := by
    unfold t
    rw [bind_iff hc,attained_region Y ν V ε δ hl]
    constructor
    · rintro ⟨W,hw,rfl⟩
      exact le_antisymm (hw U) (hu W)
    intro h; exact ⟨U,hu,h⟩
  obtain ⟨hr,ha⟩ := roots_eq t ht
  obtain ⟨d,hd⟩ := (name_iff _).mpr ha
  exact ⟨U,hu,hr,ha,⟨d,(accepts_iff t ht d).mpr hd⟩,accepts_iff t ht⟩

#print axioms finite_decisions
#print axioms algebraic_minimum
end Dictionary.QE
