import RareModel
noncomputable section
open Set Filter MeasureTheory Topology ProbabilityTheory
open scoped NNReal RealInnerProductSpace
namespace Dictionary

variable {n m : ℕ} {v : ℝ≥0} {lam : ℝ} {μ : Measure (Ambient n)}


namespace Trials

/-- A finite design with equiprobable singletons and equiprobable labelled pairs. -/
structure Design (m q : ℕ) where
  a : ℝ
  b : ℝ
  apos : 0 < a
  bpos : 0 < b
  total : m*a + q*b = 1
  L : Fin q → Fin m
  R : Fin q → Fin m
  ne : ∀ i, L i ≠ R i

variable {q : ℕ} (T : Design m q) (V U : Dict (Ambient n) m)
abbrev Sample (m q : ℕ) := Fin m ⊕ Fin q
scoped instance sampleSpace (m q : ℕ) : MeasurableSpace (Sample m q) := ⊤
scoped instance sampleSingle (m q : ℕ) : MeasurableSingletonClass (Sample m q) :=
  ⟨fun _ => trivial⟩

def prob : Sample m q → ℝ
  | .inl _ => T.a
  | .inr _ => T.b

def supp : Sample m q → Finset (Fin m)
  | .inl i => {i}
  | .inr s => {T.L s, T.R s}

def joint (s : Fin q) := (V (T.L s):Ambient n) + (V (T.R s):Ambient n)
def obs : Sample m q → Ambient n
  | .inl i => V i
  | .inr s => joint T V s

theorem prob_pos (i : Sample m q) : 0 < prob T i := by
  cases i <;> [exact T.apos; exact T.bpos]

def table := Table.law (prob T)
instance : IsProbabilityMeasure (table T) := by
  apply Table.law_prob (fun i => (prob_pos T i).le)
  rw [Fintype.sum_sum_type]
  simpa [prob] using T.total

theorem point (i : Sample m q) : (table T).real {i} = prob T i :=
  Table.real_point (fun i => (prob_pos T i).le) i

def law := (table T).map (obs T V)
instance : IsProbabilityMeasure (law T V) :=
  Measure.isProbabilityMeasure_map (measurable_of_countable _).aemeasurable

open scoped Sparse
def supports := (table T).map (supp T)
instance : IsProbabilityMeasure (supports T) :=
  Measure.isProbabilityMeasure_map (measurable_of_countable _).aemeasurable

theorem physical : noisy (Sparse.law V (supports T) (Measure.dirac 1)) 0 = law T V := by
  rw [noisy_zero,Sparse.ones_law,supports,Measure.map_map (measurable_of_countable _)
    (measurable_of_countable _)]
  unfold law
  congr 1
  funext i
  cases i with
  | inl i => simp [supp,obs]
  | inr s => simp [supp,obs,joint,T.ne s]

theorem obj (hl : 0 < lam) : objective lam (law T V) U =
    T.a * ∑ i, loss lam (V i:Ambient n) U + T.b * ∑ s, loss lam (joint T V s) U := by
  rw [law,discrete_objective _ _ hl,Fintype.sum_sum_type]
  simp [point,prob,obs,Finset.mul_sum]

theorem exact (hl : 0 < lam) (hl' : lam < 1)
    (hi : Function.Injective V)
    (hs : ∀ s, lam < ‖joint T V s‖ → ∃ j, (V j:Ambient n) = direction (joint T V s))
    (hu : Optimal lam (law T V) U) :
    ∃ τ : Equiv.Perm (Fin m), ∀ j, U (τ j) = V j := by
  have he (i : Fin m) : (V i:Ambient n) = direction (V i:Ambient n) := by
    simp [direction]
  apply Table.exact_recovery hl hi _ _ hu
  · rintro (i|s)
    · exact fun _ => ⟨i,he i⟩
    exact hs s
  exact fun j => ⟨.inl j,by rw [point]; exact T.apos,by simpa [obs] using hl',he j⟩

#print axioms physical
end Trials
end Dictionary
