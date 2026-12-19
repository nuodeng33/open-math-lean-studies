module

public import QETools
public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.Topology.Algebra.Polynomial

@[expose] public section
noncomputable section
open Set MeasureTheory SignType
open scoped Classical RealInnerProductSpace
open MAIS.PolynomialBranches MAIS.RealQuantifierElimination
open MvPolynomial
namespace Dictionary.QE
variable {A I J : Type} {m n : ℕ}
open Filter Topology

structure Name where
  poly : Polynomial ℚ
  lo : ℚ
  hi : ℚ

/-- The characteristic-zero certificate shared by the rational evaluations on reals. -/
theorem realCharZeroCanonical : CharZero ℝ :=
  @FloorSemiring.instCharZero ℝ
    (@Ring.toSemiring ℝ (@DivisionRing.toRing ℝ Real.instDivisionRing)) Real.partialOrder
    (@FloorRing.toFloorSemiring ℝ Real.instRing Real.linearOrder Real.instFloorRing)

/-- The standard rational algebra on the real numbers. -/
noncomputable def realRatAlgebraCanonical : Algebra ℚ ℝ :=
  @DivisionRing.toRatAlgebra ℝ Real.instDivisionRing realCharZeroCanonical

def Name.hit (c : Name) (r : ℝ) :=
  @Polynomial.aeval ℚ ℝ Rat.commSemiring Real.semiring realRatAlgebraCanonical r c.poly = 0 ∧ (c.lo:ℝ) < r ∧ r < c.hi

def Name.Names (c : Name) (r : ℝ) :=
  c.poly ≠ 0 ∧ ∀ s, c.hit s ↔ s = r

lemma name_iff (r : ℝ) : (∃ c : Name, c.Names r) ↔ IsAlgebraic ℚ r := by
  constructor
  · rintro ⟨c,hc,ht⟩
    exact ⟨c.poly,hc,((ht r).mpr rfl).1⟩
  rintro ⟨p,hp,hz⟩
  have ho := (show (p.rootSet ℝ \ {r}).Finite from (p.rootSet_finite ℝ).diff).isClosed.isOpen_compl
  have hr : r ∈ (p.rootSet ℝ \ {r})ᶜ := by simp
  obtain ⟨a,b,⟨ha,hb⟩,hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp (ho.mem_nhds hr)
  obtain ⟨l,hl,h₁⟩ := exists_rat_btwn ha
  obtain ⟨u,h₂,hu⟩ := exists_rat_btwn hb
  refine ⟨⟨p,l,u⟩,hp,fun s => ⟨?_,?_⟩⟩
  · rintro ⟨he,hs,hs'⟩
    by_contra hn
    exact hab (show s ∈ Ioo a b from ⟨hl.trans hs,hs'.trans hu⟩)
      ⟨Polynomial.mem_rootSet.mpr ⟨hp,he⟩,hn⟩
  rintro rfl
  exact ⟨hz,h₁,h₂⟩

def Name.test (c : Name) (r : P I) : Formula I :=
  .and (eqP (Polynomial.aeval r c.poly) 0)
    (.and (ltP (C c.lo) r) (ltP r (C c.hi)))

@[simp] lemma Name.test_iff (x : I → ℝ) (c : Name) (r : P I) :
    (c.test r).Holds x ↔ c.hit (aeval x r) := by
  simp [Name.test,Formula.Holds,Name.hit,← Polynomial.aeval_algHom_apply] <;> (intro _ _; rfl)

def ratVal (p : P Empty) : ℚ := aeval (fun e : Empty => e.elim) p

lemma rat_val (x : Empty → ℝ) (p : P Empty) : (ratVal p : ℝ) = aeval x p := by
  let f := (Algebra.ofId ℚ ℝ).comp (aeval (R := ℚ) (fun e : Empty => (e.elim : ℚ)))
  have h : (f ∘ X) = x := by funext e; cases e
  change f p = aeval x p
  rw [aeval_unique f,h]

def ratRun : SignTree Empty Bool → Bool
  | .leaf b => b
  | .test p f => ratRun (f (sign (ratVal p)))

lemma rat_run (x : Empty → ℝ) (t : SignTree Empty Bool) :
    ratRun t = t.run x := by
  induction t with
  | leaf b => rfl
  | test p f ih =>
    have h : sign (ratVal p) = sign (aeval x p) := by
      rw [← rat_val x p]; simp [sign_apply]
    rw [ratRun,h,ih,SignTree.run_test]

/-- Bind all explicitly represented input reals. Only rational signs remain. -/
def decideNamed [Fintype I] (c : I → Name) (f : Formula I) : Bool :=
  ratRun (existsVec (I := Empty)
    (.and (.allFinite fun i => (c i).test (bound i)) (f.rename Sum.inl))).eliminate

lemma decide_named [Fintype I] {c : I → Name} {x : I → ℝ}
    (hc : ∀ i, (c i).Names (x i)) (f : Formula I) :
    decideNamed c f = true ↔ f.Holds x := by
  simp only [decideNamed,rat_run (fun e : Empty => e.elim),Formula.eliminate_correct,
    existsVec_iff, Formula.Holds, Formula.holds_allFinite,Name.test_iff,bound_eval,
    Formula.holds_rename]
  constructor
  · rintro ⟨v,hv,h⟩
    have he : v = x := funext fun i => ((hc i).2 _).mp (hv i)
    subst v; exact h
  exact fun h => ⟨x,fun i => ((hc i).2 _).mpr rfl,h⟩

#print axioms name_iff
#print axioms decide_named
end Dictionary.QE
