module

public import StructureCompetition.MatrixPolynomial.SharpRangesGeometry

/-!
# Ordered private witnesses and strictly separated descending ranges

The conditions below are statements about the original closed
ranges, including the two unbounded ends. The empty product r=1
has a single private range and no descending branch to check.
-/

@[expose] public section

namespace StructureCompetition.MatrixPolynomial

open Set Filter Topology

variable {P : OddPosLeadPoly} {i j : ℕ} {x y z : ℝ}

theorem RisePrivate.all_ranges (hp : RisePrivate P j z)
    (k : Fin (P.numExtr+1)) : z ∈ (P.closedRange k).toSet ↔ k.val = 2*j := by
  constructor
  · intro hz
    rcases Nat.even_or_odd k.val with he|⟨a,ha⟩
    · exact hp k he hz
    obtain ⟨b,hb⟩ := P.even_numExtr
    have hi : 2*a+1 < P.numExtr := by omega
    have hk : k = ⟨2*a+1,by omega⟩ := Fin.ext ha
    rw [hk] at hz
    obtain ⟨hl,hr⟩ := (descent_mem_iff P hi).mp hz
    rcases lt_or_ge a j with h|h
    · exact (hr.not_gt (hp.after_max h hi)).elim
    exact (hl.not_gt (hp.before_min h hi)).elim
  · intro hk
    obtain ⟨b,hb,hz⟩ := Set.mem_iUnion₂.mp (P.increasing_branches_cover_univ (mem_univ z))
    have he := hp b (Finset.mem_filter.mp hb).2 hz
    exact (Fin.ext (he.trans hk.symm) : b = k) ▸ hz

theorem sharp_private_points (h : P.tau = (P.p.natDegree+1)/2) :
    ∃ z : Fin P.tau → ℝ, StrictMono z ∧
      ∀ i k, z i ∈ (P.closedRange k).toSet ↔ k.val = 2*i.val := by
  have hn := numExtr_of_sharp h
  choose z hz using rise_private_exists h
  refine ⟨z,?_,fun i => (hz i).all_ranges⟩
  intro i j hij
  have hi : 2*i.val+1 < P.numExtr := by omega
  exact ((hz i).before_min le_rfl hi).trans
    ((P.eval_extr_decreasing hi).trans ((hz j).after_max hij hi))

/-- Exact intersection and strict order are stated jointly for the
actual descending closed ranges with their natural input labels. -/
def OrderedDescents (P : OddPosLeadPoly) : Prop :=
  (∀ i : ℕ, ∀ hi : 2*i+1 < P.numExtr,
    (P.closedRange ⟨2*i+1,by omega⟩).toSet =
      (P.closedRange ⟨2*i,by omega⟩).toSet ∩ (P.closedRange ⟨2*(i+1),by omega⟩).toSet) ∧
  ∀ i j : ℕ, ∀ hij : i < j, ∀ hj : 2*j+1 < P.numExtr,
    ∀ x ∈ (P.closedRange ⟨2*i+1,by omega⟩).toSet,
    ∀ y ∈ (P.closedRange ⟨2*j+1,by omega⟩).toSet, x < y

theorem ordered_descents (h : P.tau = (P.p.natDegree+1)/2) : OrderedDescents P :=
  ⟨fun _ hi => sharp_descent_eq h hi,
    fun _ _ hij hj _ hx _ hy => sharp_descents_ordered h hij hj hx hy⟩

/-- Literal specialization to the prescribed primitive for every
sufficiently small positive ε, including degree one. -/
theorem sharpPoly_geometry (r : ℕ) (hr : 1 ≤ r) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ),
      let P := sharpPoly r hr ε
      P.tau = r ∧ P.numExtr = 2*(r-1) ∧ OrderedDescents P ∧
      ∃ z : Fin r → ℝ, StrictMono z ∧
        ∀ i k, z i ∈ (P.closedRange k).toSet ↔ k.val = 2*i.val := by
  filter_upwards [sharpPoly_small r hr] with ε hτ
  let P := sharpPoly r hr ε
  have he : P.tau = r := hτ
  have hd : P.p.natDegree = 2*r-1 := sharpPoly_natDegree r hr ε
  have h : P.tau = (P.p.natDegree+1)/2 := by omega
  have hn := numExtr_of_sharp h
  refine ⟨hτ,by rw [he] at hn; exact hn,ordered_descents h,?_⟩
  obtain ⟨z,hz,hpriv⟩ := sharp_private_points h
  exact ⟨fun i => z (i.cast he.symm),fun _ _ hij => hz (by simpa using hij),
    fun i k => hpriv _ k⟩

end StructureCompetition.MatrixPolynomial
