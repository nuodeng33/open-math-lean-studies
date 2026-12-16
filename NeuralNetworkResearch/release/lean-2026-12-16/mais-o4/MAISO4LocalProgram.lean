import MAISO4CompiledRisk
import MAISO4Binder
import MAISO4Compact
import MAISO4Envelope

/-! # Stationary-value selection via full-coordinate local minima
The local-minimum test is strictly stronger than checking stationarity alone.
It includes all global minima. This route avoids any chart, scale division,
vertex differentiation or genericity assumptions. -/
open scoped BigOperators Classical Topology
open MAIS.PolynomialBranches MAIS.RealQuantifierElimination
namespace MAIS.O4.Select
noncomputable section
variable {ι : Type} {m n : ℕ}

open O4FirstCap Rank

abbrev V (n m : ℕ) := (Fin n × Fin m) ⊕ Fin m

def matrix (v : V n m → ℝ) : Net n m := fun i j => v (.inl (i,j))
def bias (v : V n m → ℝ) : X m := fun j => v (.inr j)
def pack (W : Net n m) (b : X m) : V n m → ℝ := Sum.elim (fun k => W k.1 k.2) b

def cost (s : ℝ) (v : V n m → ℝ) := tiedRisk s (matrix v) (bias v)

def program (s : E ι) (v : V n m → E ι) : E ι :=
  E.loss s (fun i j => v (.inl (i,j))) (fun j => v (.inr j))

theorem program_correct (x : ι → ℝ) {s : E ι} (hs : 0 ≤ E.val x s) (hu : E.val x s ≤ 1)
    (v : V n m → E ι) :
    E.val x (program s v) = cost (E.val x s) (E.val x ∘ v) :=
  E.val_loss x hs hu _ _

def ballTest (s : ι) (v : V n m → ι) (r : ι) : Formula ι :=
  everyTuple (A := V n m) <|
    let u : V n m → E (V n m ⊕ ι) := fun i => .var (.inl i)
    let t : V n m → E (V n m ⊕ ι) := fun i => .var (.inr (v i))
    let h := E.var (Sum.inr (α:=V n m) s)
    implies (inBall (.var (.inr r)) u t) ((program h t).le (program h u))

theorem ballTest_correct (x : ι → ℝ) {s : ι} (hs : 0 ≤ x s) (hu : x s ≤ 1)
    (v : V n m → ι) {r : ι} (hr : 0 < x r) :
    (ballTest s v r).Holds x ↔ ∀ u, dist u (x ∘ v) < x r →
      cost (x s) (x ∘ v) ≤ cost (x s) u := by
  rw [ballTest,everyTuple_iff]
  apply forall_congr'
  intro u
  let y := Sum.elim u x
  have hr' : 0 < E.val y (E.var (.inr r)) := by simpa [y]
  have hs' : 0 ≤ E.val y (E.var (.inr s)) := by simpa [y]
  have hu' : E.val y (E.var (.inr s)) ≤ 1 := by simpa [y]
  rw [implies_iff,inBall_iff y hr',E.le_iff,program_correct y hs' hu',program_correct y hs' hu']
  simp [y,Function.comp_def]

def localTest (s : ι) (v : V n m → ι) : Formula ι :=
  .exists_ (.and ((0 : E (Option ι)).lt (.var none))
    (ballTest (.some s) (some ∘ v) none))

theorem localTest_correct (x : ι → ℝ) {s : ι} (hs : 0 ≤ x s) (hu : x s ≤ 1)
    (v : V n m → ι) :
    (localTest s v).Holds x ↔ IsLocalMin (cost (x s)) (x ∘ v) := by
  change _ ↔ {u | cost (x s) (x ∘ v) ≤ cost (x s) u} ∈ 𝓝 (x ∘ v)
  rw [Metric.mem_nhds_iff,localTest,Formula.Holds]
  apply exists_congr
  intro r
  rw [Formula.Holds,E.lt_iff,E.val_var,E.val_zero]
  apply and_congr_right
  intro hr
  rw [ballTest_correct (fun i => Option.elim i r x) (s := some s) (r := none) hs hu (some ∘ v) hr]
  rfl

def valueTest (n m : ℕ) (s z : ι) : Formula ι :=
  someTuple (A := V n m) <|
    .and (localTest (.inr s) Sum.inl)
      ((program (.var (.inr s)) (fun i => .var (.inl i))).eq (.var (.inr z)))

theorem valueTest_correct (n m : ℕ) (x : ι → ℝ) {s : ι}
    (hs : 0 ≤ x s) (hu : x s ≤ 1) (z : ι) :
    (valueTest n m s z).Holds x ↔
      ∃ u : V n m → ℝ, IsLocalMin (cost (x s)) u ∧ cost (x s) u = x z := by
  rw [valueTest,someTuple_iff]
  apply exists_congr
  intro u
  let y := Sum.elim u x
  have hs' : 0 ≤ E.val y (E.var (.inr s)) := by simpa [y]
  have hu' : E.val y (E.var (.inr s)) ≤ 1 := by simpa [y]
  rw [Formula.Holds,localTest_correct y (s := .inr s) hs hu,E.eq_iff,
    program_correct y hs' hu']
  simp [y,Function.comp_def]

theorem finiteExtract (t : Formula (Option ι)) (x : ι → ℝ)
    (P : ℝ → Prop) (hp : ∀ y, t.Holds (fun i => Option.elim i y x) ↔ P y)
    (hc : {y | P y}.Countable) (z : ℝ) :
    z ∈ finiteValues t.eliminate x ↔ P z := by
  have h (y : ℝ) : t.eliminate.run (fun i => Option.elim i y x) = true ↔ P y := by
    rw [Formula.eliminate_correct, hp]
  refine (mem_finiteValues_iff t.eliminate x (finite_of_countable _ _ ?_) z).trans (h z)
  exact hc.mono (fun y hy => (h y).mp hy)

def candidates (n m : ℕ) (s : ℝ) : Finset ℝ :=
  finiteValues (valueTest n m (.some ()) none).eliminate (fun _ : Unit => s)

theorem candidates_iff (n m : ℕ) {s : ℝ} (hs : 0 ≤ s) (hu : s ≤ 1) (z : ℝ) :
    z ∈ candidates n m s ↔
      ∃ u : V n m → ℝ, IsLocalMin (cost s) u ∧ cost s u = z := by
  exact finiteExtract (valueTest n m (.some ()) none) (fun _ : Unit => s)
    (fun y => ∃ u : V n m → ℝ, IsLocalMin (cost s) u ∧ cost s u = y)
    (fun y => valueTest_correct n m (fun i => Option.elim i y (fun _ : Unit => s))
      (s := .some ()) hs hu none)
    (local_countable (cost s : (V n m → ℝ) → ℝ)) z

theorem least_loss (n m : ℕ) {s : ℝ} (hs : 0 ≤ s) (hu : s < 1) :
    IsLeast (↑(candidates n m s) : Set ℝ) (frontier m n s 1) := by
  obtain ⟨W,b,_,he⟩ := attainment n m hs hu zero_le_one le_rfl
  refine ⟨(candidates_iff n m hs hu.le _).mpr ⟨pack W b,?_,he⟩,?_⟩
  · exact Filter.Eventually.of_forall fun v =>
      he.trans_le (cap_lower (unrestricted (matrix v)) (bias v))
  · intro z hz
    obtain ⟨v,_,rfl⟩ := (candidates_iff n m hs hu.le z).mp hz
    exact cap_lower (unrestricted (matrix v)) (bias v)

#print axioms candidates_iff
#print axioms least_loss

end
end MAIS.O4.Select
