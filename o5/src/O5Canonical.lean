module

public import O5Catalog
public import O5QuantitativeLaw

@[expose] public section

/-! The actual finite character data used by the manuscript, not an input
table. Class labels are conjugation pairs of character functions.
At this checkpoint the pairing norm is still presented coefficientwise;
the equivalence to the orthogonal projection is a separately tracked task. -/
open Set Filter Topology MeasureTheory MAIS.SelectionRadial
  MAIS.SelectionNonzeroLimit MAIS.SelectionPositiveBarrier MAIS.SelectionAllOff
  MAIS.SelectionLaw MAIS.SelectionNonDirac
open scoped NNReal ENNReal
namespace MAIS.O5Regular
noncomputable section
variable (G : Type) [Group G] [Fintype G] [DecidableEq G]

def chars : Finset (G → ℂ) := (catalog (G:=G)).choose
def dim : (G → ℂ) → ℕ := (catalog (G:=G)).choose_spec.choose

theorem chars_iff (φ : G → ℂ) : φ ∈ chars G ↔ NontrivialIrredChar φ :=
  (catalog (G:=G)).choose_spec.choose_spec.1 φ

theorem dim_correct {φ : G → ℂ} (hφ : φ ∈ chars G) (V : FDRep ℂ G)
    (hV : CategoryTheory.Simple V) (hVφ : V.character = φ) :
    dim G φ = Module.finrank ℂ V :=
  (catalog (G:=G)).choose_spec.choose_spec.2.1 φ hφ V hV hVφ

def paired (φ : G → ℂ) : Finset (G → ℂ) := by
  classical
  exact {φ,star φ}

abbrev Species := ↥(chars G)
def labels : Finset (Finset (G → ℂ)) := by
  classical
  exact (chars G).image (paired G)
abbrev Key := ↥(labels G)
noncomputable instance : DecidableEq (Key G) := Classical.decEq _
def labelOf (φ : Species G) : Key G := by
  classical
  exact ⟨paired G φ.val,Finset.mem_image_of_mem _ φ.property⟩

theorem χ_identity (g : G) :
    (∑ j : Species G, (dim G j.val : ℝ) * (j.val g).re) =
      (if g = 1 then (Fintype.card G : ℝ) else 0) - 1 := by
  have h := (catalog (G:=G)).choose_spec.choose_spec.2.2 g
  change (∑ φ ∈ chars G, (dim G φ : ℝ) * (φ g).re) = _ at h
  classical
  exact (Finset.sum_attach (chars G) (fun φ => (dim G φ : ℝ) * (φ g).re)).trans h

variable {I : Type} [Fintype I] [Nonempty I] [Nontrivial G]

def weight (q : Params I G) : Key G → ℝ :=
  spectralWeight (labelOf G) Subtype.val (centeredLogits q)

theorem canonical_quantitative {τ : ℝ≥0} (hτ : 0 < τ)
    {rate ε : ℝ} (hr : 0 < rate) (he : 0 < ε)
    (hε : ε * (∑ j : Species G, (dim G j.val : ℝ)) < min rate (κ G / 2))
    (p v : Seed I G → ℝ → Params I G)
    (htraj : ∀ x, p x 0 = init x ∧ Traj rate (p x) (v x))
    {limit : Seed I G → Key G → ℝ}
    (hw : ∀ (t : ℕ) k, Measurable (fun x => weight G (p x t) k))
    (ht : ∀ x k, Tendsto (fun t : ℕ => weight G (p x t) k) atTop (𝓝 (limit x k)))
    (hex : ε ∉ exceptionalThresholds (SelectionAllOff.law τ) limit) :
    0 < MAIS.SelectionGaussianQuantitative.p1 I G τ ∧
    ((2:ℝ≥0∞)⁻¹)^(2 * Fintype.card I * Fintype.card G) ≤
      SelectionLaw.law (SelectionAllOff.law τ) ε limit {∅} ∧
    SelectionLaw.law (SelectionAllOff.law τ) ε limit {∅} ≤
      1-ENNReal.ofReal (MAIS.SelectionGaussianQuantitative.p1 I G τ) ∧
    ∀ S : Set (Key G), SelectionLaw.law (SelectionAllOff.law τ) ε limit ≠ Measure.dirac S := by
  exact MAIS.SelectionGaussianQuantitative.conditional_quantitative_law hτ
    Subtype.val (labelOf G) (fun j : Species G => dim G j.val)
    (χ_identity G) hr he hε p v htraj hw ht hex

end
end MAIS.O5Regular
#print axioms MAIS.O5Regular.χ_identity
#print axioms MAIS.O5Regular.canonical_quantitative
