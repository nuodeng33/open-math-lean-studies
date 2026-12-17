module

public import MAISO2RightContinuity

@[expose] public section

/-! Direct binary-CPT specialization. A row for node v is indexed by the
assignment to its listed parents. A deterministic profile chooses one of
the four maps Bool → Bool at every node. A mask returns the observed
subassignment. The finite sum below is the unconditional utility
advantage at that outcome, not a conditional advantage given w.
Continuity uses no DAG law: it even holds for arbitrary parent lists.
For DAGs the products are the usual intervened joint masses. -/
open Set MeasureTheory Filter
open scoped BigOperators Classical ENNReal Topology
namespace MAIS.O2.Radius
noncomputable section
variable {G : Type} [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
    {K : G → Type} [∀ i, Fintype (K i)]

variable {Q : Type}

variable {V B : Type} [Fintype V] [Fintype B]

abbrev Rows (pa : G → V → Finset V) (i : G) := Σ v, (↥(pa i v) → Bool)
abbrev Outcome (obs : B → Finset V) (b : B) := ↥(obs b) → Bool
abbrev Profile (V : Type) := V → Bool → Bool

def factor (p : ℝ) (f : Bool → Bool) (y : Bool) :=
  (if f true = y then p else 0) + (if f false = y then 1-p else 0)

def binary (pa : G → V → Finset V) (obs : B → Finset V)
    (u : (V → Bool) → Bool → ℝ) : MatrixData (Rows pa) (Profile V) (Outcome obs) :=
  fun _ x b f w => ∑ y : V → Bool,
    if (fun v : ↥(obs b) => y v) = w then
      (u y true-u y false) * ∏ v, factor (x.val ⟨v,fun j => y j⟩) (f v) (y v)
    else 0

omit [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G] [Fintype B] in
theorem binary_continuous (pa : G → V → Finset V) (obs : B → Finset V)
    (u : (V → Bool) → Bool → ℝ) : smoothRows (binary pa obs u) := by
  intro i b f w
  unfold binary
  apply continuous_finsetSum
  intro y _
  by_cases h : (fun v : ↥(obs b) => y v) = w
  · simp only [if_pos h]
    apply continuous_const.mul
    apply continuous_finsetProd
    intro v _
    have ht : Continuous (fun x : Table (Rows pa i) => x.val ⟨v,fun j => y j⟩) :=
      (continuous_apply _).comp continuous_subtype_val
    unfold factor
    split_ifs
    · exact ht.add (continuous_const.sub ht)
    · exact ht.add continuous_const
    · exact continuous_const.add (continuous_const.sub ht)
    · exact continuous_const
  · simp only [if_neg h]
    exact continuous_const

theorem binary_minimax [Nonempty G] [Nonempty B] (pa : G → V → Finset V)
    (obs : B → Finset V) (u : (V → Bool) → Bool → ℝ)
    (N : Family (Rows pa)) (hn : ∀ i, IsCompact (N i)) (ha : active N)
    {δ : ℝ} (hd : 0 ≤ δ) :
    let A := binary pa obs u
    IsGreatest (floorSet N A δ) (F N A δ) ∧
    ContinuousWithinAt (F N A) (Ici δ) δ ∧
    ∀ ζ ∈ Ico (0:ℝ) (1/2),
      (∀ n, F N A δ ≤ R (experiment N A δ) ζ n) ∧
      Tendsto (R (experiment N A δ) ζ) atTop (𝓝 (F N A δ)) := by
  have hc := binary_continuous pa obs u
  obtain ⟨hg,hl⟩ := theorem2 hn ha hc hd
  exact ⟨hg,right_continuous hn ha hc hd,hl⟩

#print axioms binary_continuous
#print axioms binary_minimax

end
end MAIS.O2.Radius
