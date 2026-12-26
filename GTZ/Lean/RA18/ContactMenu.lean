module

public import RA18.ContactSpan
public import RA18.ComplementEnds

/-! A conditional menu threshold inside any least-cost obstruction.
Strategies are the null lines of the active selection constraints at
one label. These errors are distances in the input space. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight
open Matrix Finset StructureCompetition
variable {ι : Type} [Fintype ι] {r n j : ℕ} {A : Matrix ι (Fin r) ℝ} {w : ι → ℝ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]

theorem contact_menu (hm : Minimum A w) (hr : 1 ≤ r) (i : ι)
    (e : (Fin r → ℝ) ≃ₗ[ℝ] E)
    (hs : ∀ x : E, x ≠ 0 → DifferentiableAt ℝ (fun y : E => ‖y‖) x)
    (hj : 1 ≤ j) :
    let B := lines (axes A w i e)
    (W B (Metric.sphere 0 1) j < 1 ↔ r ≤ j) ∧
    (j < r → W_inf B (Metric.sphere 0 1) < 1 ∧ W B (Metric.sphere 0 1) j = 1) := by
  have : Nonempty (AtLabel A w i) := has_contact hm hr i
  have hd : Module.finrank ℝ E = r := by
    rw [← e.finrank_eq,Module.finrank_pi,Fintype.card_fin]
  exact line_threshold hd (axes_span hm i e) hs hj

def realLines (A : Matrix ι (Fin r) ℝ) (w : ι → ℝ) (i : ι) :
    AtLabel A w i → Set (EuclideanSpace ℝ (Fin r)) :=
  lines (axes A w i (WithLp.linearEquiv 2 ℝ (Fin r → ℝ)).symm)

theorem contact_euclidean (hm : Minimum A w) (hr : 1 ≤ r) (i : ι) (hj : 1 ≤ j) :
    (W (realLines A w i) (Metric.sphere 0 1) j < 1 ↔ r ≤ j) ∧
    (j < r → W_inf (realLines A w i) (Metric.sphere 0 1) < 1 ∧
      W (realLines A w i) (Metric.sphere 0 1) j = 1) := by
  have : Nonempty (Fin r) := ⟨⟨0,hr⟩⟩
  exact contact_menu hm hr i (E := EuclideanSpace ℝ (Fin r))
    (WithLp.linearEquiv 2 ℝ (Fin r → ℝ)).symm
    (fun _ hx => DifferentiableAt.norm ℝ differentiableAt_id hx) hj

theorem failure_iff_menu :
    ¬ Original ↔ ∃ (r n : ℕ) (A : Frame n r) (w : Fin n → ℝ),
      3 ≤ r ∧ 2*r ≤ n ∧ n ≤ r*(r+1)/2 ∧ Extremal A w ∧
      ∀ i j, 1 ≤ j →
        (W (realLines A w i) (Metric.sphere 0 1) j < 1 ↔ r ≤ j) ∧
        (j < r → W_inf (realLines A w i) (Metric.sphere 0 1) < 1 ∧
          W (realLines A w i) (Metric.sphere 0 1) j = 1) := by
  constructor
  · intro h
    obtain ⟨r,n,A,w,hr,hlo,hhi,he,_⟩ := obstruction_iff.mp h
    exact ⟨r,n,A,w,hr,hlo,hhi,he,fun i _ => contact_euclidean he.minimum he.posRank i⟩
  rintro ⟨_,_,_,_,_,_,_,he,_⟩
  exact he.failure

end RA18.Weight
