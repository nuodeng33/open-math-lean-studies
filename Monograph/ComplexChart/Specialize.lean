module

public import ComplexChart.Dominance
public import ComplexChart.Circuit
public import MatrixCertificates.MultiplicationRank32Open

/-! Symbolic coefficient map and certified specialization to each six-product polynomial wire. -/
@[expose] public section
namespace MultiplicationBudget.ComplexChart
open Filter Topology Polynomial MultiplicationBudget.Rank32
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 2000000

abbrev Vec := Fin 33 → ℂ
abbrev Parameters := Fin 35 → ℂ
abbrev Coeff := MvPolynomial (Fin 33) ℂ

def embed (x : Fin 33 → ℝ) : Vec := fun i => x i

def program {R : Type*} [CommSemiring R] (s : Shape) (w : Fin 35 → R) : R[X] :=
  wire s (fun i => C (w i)) X

lemma program_map {R S : Type*} [CommSemiring R] [CommSemiring S] (s : Shape)
    (w : Fin 35 → R) (f : R →+* S) : (program s w).map f = program s (fun i => f (w i)) := by
  have h := wire_map s (fun g : R[X] => g.map f) (fun _ _ => Polynomial.map_add f)
    (fun _ _ => Polynomial.map_mul f) (fun i => C (w i)) X
  simpa only [Function.comp_def,map_C,map_X,program] using h

def coeffs {R : Type*} [CommSemiring R] (p : R[X]) (i : Fin 33) := p.coeff i.val

def symbolic (s : Shape) (W : Fin 35 → Coeff) : Fin 33 → Coeff := coeffs (program s W)

lemma coeffs_program {R S : Type*} [CommSemiring R] [CommSemiring S] (s : Shape)
    (w : Fin 35 → R) (f : R →+* S) (i : Fin 33) :
    f (coeffs (program s w) i) = coeffs (program s (fun j => f (w j))) i := by
  rw [← program_map,coeffs,coeffs,coeff_map]

theorem specialize (s : Shape) (W : Fin 35 → Coeff) (x : Vec) :
    points (symbolic s W) x = coeffs (program s (points W x)) := by
  exact funext (coeffs_program s W (MvPolynomial.eval x))

theorem real_specialize (s : Shape) (W : Fin 35 → Coeff) (w : Fin 35 → ℝ) (x : Vec)
    (hw : ∀ i, MvPolynomial.eval x (W i) = (w i : ℂ)) :
    points (symbolic s W) x = embed (coeffs (program s w)) := by
  have h : points W x = fun i => Complex.ofRealHom (w i) := funext hw
  rw [specialize,h]
  exact funext fun i => (coeffs_program s w Complex.ofRealHom i).symm

def exactImage (s : Shape) (W : Fin 35 → Coeff) : Set Vec :=
  {y | ∃ x : Vec, let p := program s (points W x)
                 p.natDegree = 32 ∧ Computes (inputs ℂ) 6 p ∧ coeffs p = y}

def ContainsPrincipal (U : Set Vec) : Prop :=
  ∃ q : Coeff, q ≠ 0 ∧ {y | MvPolynomial.eval y q ≠ 0} ⊆ U

lemma ContainsPrincipal.dense {U : Set Vec} (h : ContainsPrincipal U) : Dense U := by
  obtain ⟨q,hq,hu⟩ := h
  exact (dense_principal _ hq).mono hu

theorem cover_real (s : Shape) (W : Fin 35 → Coeff) (z : Fin 33 → ℝ)
    (hc : ∀ᶠ w in 𝓝 z, embed w ∈ Set.range (points (symbolic s W))) :
    ContainsPrincipal (exactImage s W) := by
  obtain ⟨q,hq,_,hu⟩ := dense_exact_outputs _ z hc (Fin.last 32)
  refine ⟨q,hq,fun y hy => ?_⟩
  obtain ⟨ht,x,rfl⟩ := hu y hy
  rw [specialize] at ht ⊢
  refine ⟨x,?_,wire_computes _ _,rfl⟩
  exact le_antisymm (wire_degree _ _) (le_natDegree_of_ne_zero ht)

def sameDegree : Set Vec :=
  {y | ∃ p : ℂ[X], p.natDegree = 32 ∧ Computes (inputs ℂ) 6 p ∧ coeffs p = y}

theorem exact_subset (s : Shape) (W : Fin 35 → Coeff) : exactImage s W ⊆ sameDegree := by
  rintro y ⟨x,hx⟩
  exact ⟨program s (points W x),hx⟩

end
end MultiplicationBudget.ComplexChart
