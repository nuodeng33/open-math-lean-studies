module

public import StructureCompetition.IsolatedGaps.SignedScale

/-! The four fixed tests are polynomial inequalities in the full normalized chart. -/
@[expose] public section
namespace StructureCompetition.IsolatedGaps
open PencilSelection Polynomial Submodule Module RealProjection Set SemiGeometry
open scoped Polynomial
noncomputable section

abbrev Normal56 := Space .eight
def value56 (x : Normal56) := encode .eight 1 x

def fixedCost (t : ℝ) (x : Normal56) := normSq .eight (residue56 t (value56 x) x.1)
def fixedRegion (t : ℝ) := {x : Normal56 | FixedHit t (value56 x)}
def smallCost (x : Normal56) := |(value56 x).coeff 3| + |(value56 x).coeff 4| + |(value56 x).coeff 5|

def extra56 (x : Normal56) := (∃ t ∈ fourSlopes, x ∈ fixedRegion t) ∨ Moves 1 (value56 x)

def safe56 := {x : Normal56 | (∀ t ∈ fourSlopes, x ∉ fixedRegion t) ∧ smallCost x < 1}

variable {E : Type} [AddCommGroup E] [Module ℝ E] {p : E → ℝ[X]}

lemma clean_rows (t : ℝ) (hp : Rows p) : Rows (fun x => cleanSlope t (p x)) := by
  have h (n : ℕ) {q : E → ℝ[X]} (hq : Rows q) :
      Rows (fun x => trim n (X^n) (q x)) := (Rows.fixed _).trimmed _ hq
  have he := h 6 (h 7 (h 14 (h 21 (h 28 hp))))
  exact he.early.sub ((Rows.fixed (X^3)).scale ((IsPoly.const t).mul (he 4)))

lemma fixedCost_poly (t : ℝ) : IsPoly (fixedCost t) :=
  Rows.square_sum .eight (clean_rows t ((encode_rows .eight 1).sub
    (Rows.head .eight PMap.fst.scalar (.const 1))))

theorem fixedRegion_test (t : ℝ) (x : Normal56) :
    x ∈ fixedRegion t ↔ 4-x.1 ≤ fixedCost t x := fixed_iff t (encode_head .eight 1 x)

theorem fixedRegion_closed (t : ℝ) : IsClosed (fixedRegion t) := by
  rw [show fixedRegion t = {x | 4-x.1 ≤ fixedCost t x} from Set.ext (fixedRegion_test t)]
  exact isClosed_le (continuous_const.sub continuous_fst) (poly_continuous (fixedCost_poly t))

theorem fixedRegion_semi (t : ℝ) : Semi (fun x => x ∈ fixedRegion t) :=
  (((IsPoly.const 4).sub PMap.fst.scalar).le (fixedCost_poly t)).congr
    (fun x => (fixedRegion_test t x).symm)

lemma smallCost_continuous : Continuous smallCost := by
  have h (i : ℕ) := (poly_continuous (encode_rows .eight 1 i)).abs
  exact ((h 3).add (h 4)).add (h 5)

theorem safe_open : IsOpen safe56 := by
  rw [safe56,Set.ofPred_and]
  refine IsOpen.inter ?_ (isOpen_lt smallCost_continuous continuous_const)
  rw [show {x : Normal56 | ∀ t ∈ fourSlopes, x ∉ fixedRegion t} =
      (⋃ t ∈ fourSlopes, fixedRegion t)ᶜ by ext;simp]
  exact (isClosed_biUnion_finset (fun t _ => fixedRegion_closed t)).isOpen_compl

lemma safe_excludes {x : Normal56} (h : x ∈ safe56) : ¬extra56 x := by
  rintro (⟨t,ht,hm⟩|hm)
  · exact h.1 t ht hm
  exact h.2.not_ge (cost_of_move hm)

end

end StructureCompetition.IsolatedGaps
