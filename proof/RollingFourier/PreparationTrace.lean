module
public import RollingFourier.RollingTree
public import RollingFourier.SourceMixtures

@[expose] public section
namespace MultiplicationBudget.RollingFourier
open Finset MeasureTheory OriginalOuter OriginalIndex WeightedSinc DiscreteFourier
noncomputable section

inductive SumTrace (p : Law) : ℕ → Law → Type 1
  | zero : SumTrace p 0 p
  | next {d : ℕ} {q : Law} (prev : SumTrace p d q) (step : RetainedLevel (q.combine q)) :
      SumTrace p (d+1) step.out

def SumTrace.tree {p : Law} : {d : ℕ} → {q : Law} → SumTrace p d q → RollingTree q
  | _,_,.zero => .leaf p
  | _,_,.next prev step => .sum prev.tree step

lemma SumTrace.folded_phi {p q : Law} {d : ℕ} (s : SumTrace p d q) (h : ℕ) (t : ℝ) :
    (s.tree.folded h).phi t = p.phi t^(2^d*h) := by
  induction s generalizing h with
  | zero => simp [SumTrace.tree,RollingTree.folded,Law.phi_repeat]
  | @next d q prev step ih =>
    simp only [SumTrace.tree,RollingTree.folded,ih,pow_succ]
    congr 1
    ring

inductive PreparationTrace (P : ℕ → Law) (d : ℕ → ℕ) : ℕ → Law → Type 1
  | first {p : Law} (cur : SumTrace (P 1) (d 1) p) : PreparationTrace P d 1 p
  | next {i : ℕ} {old cur : Law} (prev : PreparationTrace P d i old)
      (now : SumTrace (P (i+1)) (d (i+1)) cur) (merge : RetainedLevel (cur.combine old)) :
      PreparationTrace P d (i+1) merge.out

def PreparationTrace.tree {P : ℕ → Law} {d : ℕ → ℕ} : {g : ℕ} → {p : Law} → PreparationTrace P d g p → RollingTree p
  | _,_,.first cur => cur.tree
  | _,_,.next prev cur merge => .merge cur.tree prev.tree merge

lemma PreparationTrace.pos {P : ℕ → Law} {d : ℕ → ℕ} {g : ℕ} {p : Law}
    (s : PreparationTrace P d g p) : 0<g := by
  cases s <;> omega

lemma PreparationTrace.source_product {P : ℕ → Law} {d : ℕ → ℕ} {g : ℕ} {p : Law}
    (s : PreparationTrace P d g p) (h : ℕ) (t : ℝ) :
    ‖(s.tree.folded h).phi t‖^2 = ∏ i∈indices g, ‖(P i).phi t‖^(2*h*2^(d i)) := by
  classical
  induction s with
  | first cur =>
    simp only [PreparationTrace.tree,SumTrace.folded_phi,norm_pow,← pow_mul]
    have H : indices 1 = {1} := by ext i; simp [indices]
    rw [H,prod_singleton]
    congr 1
    ring
  | @next i old cur prev now merge ih =>
    simp only [PreparationTrace.tree,RollingTree.folded,Law.phi_combine,norm_mul,mul_pow,
      SumTrace.folded_phi,norm_pow,← pow_mul]
    rw [ih]
    have HI : indices (i+1) = insert (i+1) (indices i) := by
      have H := prev.pos
      ext j
      simp [indices]
      omega
    rw [HI,prod_insert (by simp [indices])]
    congr 1
    congr 1
    ring

/-- Actual original mixture family, with dummy law only on out-of-range indices. -/
def originalMixtures (G : ℕ → Finset ℕ) (i : ℕ) : Law :=
    mixtureLaw (sourceLawOrOne (G i)) (sourceLawOrOne (G 1))

lemma preparation_original_source {G : ℕ → Finset ℕ} {d : ℕ → ℕ} {g : ℕ} {p : Law}
    (s : PreparationTrace (originalMixtures G) d g p) (h : ℕ) (t : ℝ)
    (hG : ∀ i∈indices g, 0<(G i).card) :
    ‖(s.tree.folded h).phi t‖^2 = sharedProductOne g G (fun i => ((2*h*2^(d i):ℕ):ℝ)) t := by
  rw [s.source_product]
  exact source_product_identity g G (fun i => 2*h*2^(d i)) s.pos hG t
end
end MultiplicationBudget.RollingFourier
