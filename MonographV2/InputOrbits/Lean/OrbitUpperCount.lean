import OrbitUpperAlgebra
import OrbitCoordinates

/-! Polynomial families for the mean, centered half-difference and readout. -/

namespace MF25.FullOrbit
open Polynomial StructureCompetition.PencilSelection StructureCompetition.PrefixFamilies
open scoped Polynomial
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 10000

namespace Upper
variable {n m : ℕ} {V : Reg}

def liftBasis (b : Fin n → ℝ[X]) (x : Fin n → MvPolynomial (Fin m) ℝ) :
    Family (Fin m) := ∑ i, C (x i) * (b i).map MvPolynomial.C

theorem liftBasis_apply (b : Fin n → ℝ[X]) (x : Fin n → MvPolynomial (Fin m) ℝ)
    (v : Fin m → ℝ) :
    (liftBasis b x).map (MvPolynomial.eval v) = comb b (MvPolynomial.eval v ∘ x) := by
  rw [liftBasis,Polynomial.map_sum,comb]
  apply Finset.sum_congr rfl
  intro i _
  rw [Polynomial.map_mul,map_C]
  congr 1
  ext j
  rw [coeff_map,coeff_map,MvPolynomial.eval_C]

def basis_count (V : Reg) (n : ℕ) : Prop :=
  parametrized (n+1) (fun p => p ∈ V) ∧
  parametrized n (fun p => p ∈ V ∧ p.coeff 0 = 0)

theorem basis_count_of (b : Fin (n+1) → ℝ[X]) (take : ℝ[X] → Fin (n+1) → ℝ)
    (ex : ∀ p ∈ V, p = comb b (take p)) (zero : ∀ p, take p 0 = p.coeff 0) :
    basis_count V n := by
  constructor
  · refine ⟨liftBasis b MvPolynomial.X,?_⟩
    intro p hp
    refine ⟨take p,?_⟩
    rw [liftBasis_apply]
    simpa [Function.comp_def] using (ex p hp).symm
  let x : Fin (n+1) → MvPolynomial (Fin n) ℝ := Fin.cases 0 MvPolynomial.X
  refine ⟨liftBasis b x,?_⟩
  rintro p ⟨hp,hz⟩
  let v := fun i : Fin n => take p i.succ
  have e : MvPolynomial.eval v ∘ x = take p := by
    funext i
    cases i using Fin.cases with
    | zero => simp [x,zero p,hz]
    | succ j => simp [x,v]
  exact ⟨v,by rw [liftBasis_apply,e,←ex p hp]⟩

theorem countA : basis_count spaceA 7 :=
  basis_count_of basisA takeA (fun _ hp => expandA hp) (fun _ => rfl)

theorem countB : basis_count spaceB 7 :=
  basis_count_of basisB takeB (fun _ hp => expandB hp) (fun _ => rfl)

theorem countS : basis_count spaceS 13 :=
  basis_count_of basisS takeS (fun _ hp => expandS hp) (fun _ => rfl)

def monicAt (s : ℕ) (M : ℝ[X]) : Prop := M.Monic ∧ M.natDegree = s

def specialMean (M : ℝ[X]) : Prop :=
  monicAt 17 M ∧ M.coeff 13 = -2 * M.coeff 15

theorem coefficient_chart {s : ℕ} {P : ℝ[X] → Prop} (x : ℕ → MvPolynomial (Fin n) ℝ)
    (fits : ∀ p, P p → monicAt s p ∧
      ∃ v : Fin n → ℝ, ∀ i < s, MvPolynomial.eval v (x i) = p.coeff i) :
    parametrized n P := by
  let F : Family (Fin n) := (∑ i ∈ Finset.range s, C (x i)*X^i) + X^s
  refine ⟨F,?_⟩
  intro p hp
  obtain ⟨⟨hm,hd⟩,v,hv⟩ := fits p hp
  have top : p.coeff s = 1 := by rw [←hd,hm.coeff_natDegree]
  have e := p.as_sum_range_C_mul_X_pow' (show p.natDegree < s+1 by omega)
  rw [Finset.sum_range_succ,top,map_one,one_mul] at e
  refine ⟨v,?_⟩
  unfold F
  rw [Polynomial.map_add,Polynomial.map_sum,Polynomial.map_pow,map_X]
  apply Eq.trans _ e.symm
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [Polynomial.map_mul,map_C,Polynomial.map_pow,map_X,hv _ (Finset.mem_range.mp hi)]

def knob (n i : ℕ) : MvPolynomial (Fin n) ℝ :=
  if h : i<n then MvPolynomial.X ⟨i,h⟩ else 0

theorem monic_count (s : ℕ) : parametrized s (monicAt s) := by
  apply coefficient_chart (s:=s) (knob s)
  intro p hp
  exact ⟨hp,fun i => p.coeff i.val,fun i hi => by simp [knob,hi]⟩

theorem special_count : parametrized 16 specialMean := by
  let x : ℕ → MvPolynomial (Fin 16) ℝ := fun i =>
    if i<13 then knob 16 i else if i=13 then -2*knob 16 14 else knob 16 (i-1)
  apply coefficient_chart (s:=17) x
  rintro p ⟨hp,hr⟩
  let v := fun i : Fin 16 => if i.val<13 then p.coeff i.val else p.coeff (i.val+1)
  refine ⟨hp,v,?_⟩
  intro i hi
  interval_cases i <;> norm_num [x,v,knob,hr]

#print axioms countA
#print axioms countB
#print axioms countS
#print axioms monic_count
#print axioms special_count
end Upper

end
end MF25.FullOrbit
