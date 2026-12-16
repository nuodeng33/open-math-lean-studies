import MAISO4Selector

/-! O4 v2 §5: exact, dimension-uniform sublevel sign semantics.
  The same sign tree accepts the (q,h,y) data for both threshold queries.
  This direct comparison tree is an independent reference; it is not the
  signed-perturbation trace algorithm in the proof of the paper.
-/
open scoped BigOperators Classical Topology
open MAIS.PolynomialBranches MAIS.RealQuantifierElimination
namespace MAIS.O4.V2
noncomputable section
open O4FirstCap Rank Set Select

abbrev Inputs := Option Bool
abbrev Table := SignTree Inputs Bool

def pair (q z : ℝ) : Bool → ℝ := fun i => if i then z else q
def input (q h y : ℝ) : Inputs → ℝ := fun i => Option.elim i y (pair q h)

def Correct (n m : ℕ) (t : Table) : Prop :=
  ∀ ⦃q h y : ℝ⦄, 0 < q → q < 1 → h ∈ Icc (0:ℝ) 1 →
    (t.run (input q h y) = true ↔ frontier m n (1-q) (Real.sqrt h) ≤ y)

variable {ι : Type} {m n : ℕ}

def squared (h : E ι) (v : V n m → E ι) : Formula ι :=
  let g := E.gram (fun i j => v (.inl (i,j)))
  .allFinite fun i => .allFinite fun j =>
    if i=j then .constant true else ((g i j).power 2).le (h * g i i * g j j)

theorem squared_iff (x : ι → ℝ) {h : E ι} (hh : 0 ≤ E.val x h)
    (v : V n m → E ι) :
    (squared h v).Holds x ↔ gramCap (matrix (E.val x ∘ v)) (Real.sqrt (E.val x h)) := by
  rw [squared, gram_squared (Real.sqrt_nonneg _) _, Real.sq_sqrt hh]
  simp only [Formula.holds_allFinite]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro j
  by_cases hj : i=j
  · simp [hj,Formula.Holds]
  · rw [if_neg hj,E.le_iff,E.val_power,E.val_mul,E.val_mul]
    simp [hj,E.gram,Select.matrix,Matrix.mul_apply]

def sublevel (n m : ℕ) : Formula Inputs :=
  someTuple (A:=V n m) <|
    let v : V n m → E (V n m ⊕ Inputs) := fun i => .var (.inl i)
    .and (squared (.var (.inr (some true))) v)
      ((program (1 - .var (.inr (some false))) v).le (.var (.inr none)))

theorem sublevel_iff (n m : ℕ) {q h y : ℝ} (hq : 0 < q) (hq' : q < 1) (hh : h ∈ Icc (0:ℝ) 1) :
    (sublevel n m).Holds (input q h y) ↔
      ∃ W : Net n m, ∃ b : X m, gramCap W (Real.sqrt h) ∧ tiedRisk (1-q) W b ≤ y := by
  rw [sublevel,someTuple_iff]
  let x := input q h y
  have step (u : V n m → ℝ) :
      let v : V n m → E (V n m ⊕ Inputs) := fun i => .var (.inl i)
      (Formula.and (squared (.var (.inr (some true))) v)
        ((program (1 - .var (.inr (some false))) v).le (.var (.inr none)))).Holds (Sum.elim u x) ↔
        gramCap (matrix u) (Real.sqrt h) ∧ cost (1-q) u ≤ y := by
    let w := Sum.elim u x
    have hS : E.val w (1 - E.var (.inr (some false))) = 1 - q := by
      rw [E.val_sub,E.val_one,E.val_var]; rfl
    have hH : E.val w (E.var (.inr (some true))) = h := E.val_var _ _
    have hY : E.val w (E.var (.inr none)) = y := E.val_var _ _
    have hU : E.val w ∘ (fun i => E.var (.inl i)) = u := by funext i; simp [w]
    have hs := (sub_nonneg.mpr hq'.le).trans_eq hS.symm
    have hu := hS.trans_le (sub_le_self _ hq.le)
    have hg := hh.1.trans_eq hH.symm
    dsimp only
    rw [Formula.Holds,squared_iff _ hg,E.le_iff,program_correct _ hs hu,hU,hH,hY,hS]
  refine Iff.trans (exists_congr (fun u => step u)) ?_
  constructor
  · rintro ⟨u,hg,hc⟩
    exact ⟨matrix u,bias u,hg,hc⟩
  · rintro ⟨W,b,hg,hc⟩
    exact ⟨pack W b,hg,hc⟩

def reference (n m : ℕ) : Table := (sublevel n m).eliminate

theorem reference_correct (n m : ℕ) : Correct n m (reference n m) := by
  intro q h y hq hq' hh
  rw [reference,Formula.eliminate_correct,sublevel_iff _ _ hq hq' hh]
  constructor
  · rintro ⟨W,b,hg,hc⟩
    exact (cap_lower hg b).trans hc
  · intro hp
    have hr : Real.sqrt h ≤ 1 := Real.sqrt_le_iff.mpr ⟨zero_le_one,by simpa using hh.2⟩
    obtain ⟨W,b,hcap,he⟩ := attainment n m (sub_nonneg.mpr hq'.le)
      (sub_lt_self _ hq) (Real.sqrt_nonneg _) hr
    exact ⟨W,b,hcap,he.trans_le hp⟩

#print axioms squared_iff
#print axioms sublevel_iff
#print axioms reference_correct

end
end MAIS.O4.V2
