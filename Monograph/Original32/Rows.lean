module

public import Original32.Twin

/-! The projection of genuine B outputs has no gap in the five tested rows. -/
@[expose] public section
namespace MultiplicationBudget.Original32

open Polynomial Rank32 Chart Product24Twins Filter Topology
noncomputable section

open Degree32FiveCoefficients

def rows (p : ℝ[X]) : Fin 5 → ℝ := ![p.coeff 23,p.coeff 24,p.coeff 15,p.coeff 16,p.coeff 7]

def form (y : Fin 5 → ℝ) := discriminant (y 1) (y 3) (y 0) (y 2) (y 4)

def contraction (a b A B l : ℝ) : Fin 5 → ℝ :=
  ![2*l,a+2*b+A,l*(2*(a+b)+A),b^2+2*a*b+A*(a+b)+B,l*(2*a*b+A*a+B)]

def contracted : Set (Fin 5 → ℝ) := {y | ∃ a b A B l, contraction a b A B l = y}

def actualB : Set ℝ[X] := {p | p.natDegree = 32 ∧ p.Monic ∧ p.coeff 31 = 0 ∧
  Computes (inputs ℝ) 6 p ∧ ∃ w : Weights, wire .product20 (fun j => C (w j)) X = p}

theorem actualB_image : rows '' actualB = Set.univ := by
  apply Set.eq_univ_of_forall
  intro y
  obtain ⟨w,hc,hd,hm,ht,h0,h1,h2,h3,h4⟩ := product20_five_coefficients (y 0) (y 1) (y 2) (y 3) (y 4)
  refine ⟨_,⟨hd,hm,ht,hc,w,rfl⟩,?_⟩
  funext j
  fin_cases j
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4

lemma contraction_nonneg {y : Fin 5 → ℝ} (hy : y ∈ closure contracted) :
    0 ≤ form y := by
  have hc : IsClosed {z | 0 ≤ form z} :=
    isClosed_le continuous_const (by unfold form discriminant; fun_prop)
  have hs : contracted ⊆ {z | 0 ≤ form z} := by
    rintro _ ⟨a,b,A,B,l,rfl⟩
    exact (sq_nonneg (l*A)).trans_eq (contracted_discriminant a b A B l).symm
  exact closure_minimal hs hc hy

theorem contracted_miss_realizable :
    ∃ U : Set (Fin 5 → ℝ), IsOpen U ∧ U.Nonempty ∧
      Disjoint U (closure contracted) ∧ U ⊆ rows '' actualB := by
  let U := {y : Fin 5 → ℝ | form y < 0}
  refine ⟨U,isOpen_lt (by unfold form discriminant; fun_prop) continuous_const,?_,?_,?_⟩
  · refine ⟨![6,1,0,0,-4],?_⟩
    change discriminant 1 0 6 0 (-4) < 0
    norm_num [discriminant]
  · exact Set.disjoint_left.mpr fun _ h h' => (contraction_nonneg h').not_gt h
  · rw [actualB_image]; exact Set.subset_univ _

theorem test_rows_iff (Q : (Fin 5 → ℝ) → Prop) :
    (∀ p ∈ actualB, Q (rows p)) ↔ ∀ y, Q y := by
  refine ⟨fun h y => ?_,fun h p _ => h (rows p)⟩
  have hy : y ∈ rows '' actualB := by rw [actualB_image]; trivial
  obtain ⟨p,hp,rfl⟩ := hy
  exact h _ hp

end

end MultiplicationBudget.Original32
