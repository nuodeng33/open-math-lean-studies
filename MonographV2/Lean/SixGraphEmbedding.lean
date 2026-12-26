import GraphRealValuation
namespace ChapterSixVolume
noncomputable section
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

/-- A structural embedding may replace an input by any node of the target.
The original DAG stores commutative operations in sorted child order. -/
def graphEmbedsAt (h : Array GraphOp) (f : ℕ → ℕ) (i : ℕ) : GraphOp → Prop
  | .input j => j = i
  | .const a b => h[f i]? = some (.const a b)
  | .add j k => h[f i]? = some (.add (min (f j) (f k)) (max (f j) (f k)))
  | .sub j k => h[f i]? = some (.sub (f j) (f k))
  | .mul j k => h[f i]? = some (.mul (min (f j) (f k)) (max (f j) (f k)))

instance (h : Array GraphOp) (f : ℕ → ℕ) (i : ℕ) (op : GraphOp) :
    Decidable (graphEmbedsAt h f i op) := by
  cases op <;> unfold graphEmbedsAt <;> infer_instance

def GraphEmbedding (g h : Array GraphOp) (f : ℕ → ℕ) : Prop :=
  ∀ i : Fin g.size, graphEmbedsAt h f i.val (g[i.val]'i.isLt)

instance (g h : Array GraphOp) (f : ℕ → ℕ) : Decidable (GraphEmbedding g h f) := by
  unfold GraphEmbedding
  infer_instance

theorem graphEmbedding_real (g h : Array GraphOp) (f : ℕ → ℕ)
    (ht : GraphTopological g) (he : GraphEmbedding g h f)
    (x v : ℕ → ℝ) (hv : GraphRealizes h x v) :
    ∀ i, i < g.size → evalGraphReal g (fun j => v (f j)) i = v (f i) := by
  have hg := evalGraphReal_realizes g (fun j => v (f j)) ht
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    have hget : g[i]? = some (g[i]'hi) := Array.getElem?_eq_getElem hi
    have hr := hg i _ hget
    have he' := he ⟨i,hi⟩
    have ht' := ht ⟨i,hi⟩
    change graphEmbedsAt h f i (g[i]'hi) at he'
    change (g[i]'hi).parentsBefore i at ht'
    generalize hop : g[i]'hi = op at hr he' ht'
    cases op with
    | input j =>
      simp only [graphEmbedsAt] at he'
      simpa [graphOpReal,he'] using hr
    | const a b =>
      have hh := hv (f i) (.const a b) he'
      exact hr.trans hh.symm
    | add j k =>
      have hh := hv (f i) (.add (min (f j) (f k)) (max (f j) (f k))) he'
      change j < i ∧ k < i at ht'
      change evalGraphReal g (fun j => v (f j)) i =
        evalGraphReal g (fun j => v (f j)) j + evalGraphReal g (fun j => v (f j)) k at hr
      rw [ih j ht'.1 (lt_trans ht'.1 hi), ih k ht'.2 (lt_trans ht'.2 hi)] at hr
      rw [hr,hh]
      change v (f j) + v (f k) = v (min (f j) (f k)) + v (max (f j) (f k))
      rcases le_total (f j) (f k) with hj | hk
      · rw [min_eq_left hj,max_eq_right hj]
      · rw [min_eq_right hk,max_eq_left hk,add_comm]
    | sub j k =>
      have hh := hv (f i) (.sub (f j) (f k)) he'
      change j < i ∧ k < i at ht'
      change evalGraphReal g (fun j => v (f j)) i =
        evalGraphReal g (fun j => v (f j)) j - evalGraphReal g (fun j => v (f j)) k at hr
      rw [ih j ht'.1 (lt_trans ht'.1 hi), ih k ht'.2 (lt_trans ht'.2 hi)] at hr
      exact hr.trans hh.symm
    | mul j k =>
      have hh := hv (f i) (.mul (min (f j) (f k)) (max (f j) (f k))) he'
      change j < i ∧ k < i at ht'
      change evalGraphReal g (fun j => v (f j)) i =
        evalGraphReal g (fun j => v (f j)) j * evalGraphReal g (fun j => v (f j)) k at hr
      rw [ih j ht'.1 (lt_trans ht'.1 hi), ih k ht'.2 (lt_trans ht'.2 hi)] at hr
      rw [hr,hh]
      change v (f j) * v (f k) = v (min (f j) (f k)) * v (max (f j) (f k))
      rcases le_total (f j) (f k) with hj | hk
      · rw [min_eq_left hj,max_eq_right hj]
      · rw [min_eq_right hk,max_eq_left hk,mul_comm]

#print axioms graphEmbedding_real
end
end ChapterSixVolume
