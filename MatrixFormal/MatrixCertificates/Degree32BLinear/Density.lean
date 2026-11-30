import MatrixCertificates.Degree32BLinear.Regular

namespace MultiplicationBudget.Degree32BLinear
open Polynomial Normal
noncomputable section

/-! ### Density of regular weights in the centered raw source -/

def normalizedSources : Set (Fin 35 → ℝ) := {z | z 34=1 ∧ z 0+z 1=0}
def regularSources : Set (Fin 35 → ℝ) := {z | z ∈ normalizedSources ∧ sourceGuard z≠0}

/-- Retraction onto the actual centered-monic affine plane of raw weights. -/
def normalizeWeights {K : Type*} [CommRing K] (z : Fin 35→K) (i : Fin 35) : K :=
  if i=34 then 1 else if i=1 then -z 0 else z i

def sourceGuardPolynomial : MvPolynomial (Fin 35) ℝ :=
  sourceGuard (normalizeWeights (fun i=>MvPolynomial.X i))

private theorem normalized_mem (z : Fin 35→ℝ) : normalizeWeights z∈normalizedSources := by
  simp [normalizedSources,normalizeWeights,show (0 : Fin 35)≠34 by decide,show (1 : Fin 35)≠34 by decide]

private theorem normalized_fix (z : Fin 35→ℝ) (h : z∈normalizedSources) : normalizeWeights z=z := by
  obtain ⟨one,sum⟩ := h
  funext i
  by_cases a : i=34
  · subst i; simp [normalizeWeights,one]
  by_cases b : i=1
  · subst i; simp [normalizeWeights,show (1 : Fin 35)≠34 by decide]; linarith only [sum]
  · simp [normalizeWeights,a,b]

theorem sourceGuardPolynomial_eval (z : Fin 35→ℝ) :
    MvPolynomial.eval z sourceGuardPolynomial = sourceGuard (normalizeWeights z) := by
  rw [sourceGuardPolynomial,sourceGuard_map]
  congr 1; funext i
  by_cases a : i=34 <;> by_cases b : i=1 <;> simp [normalizeWeights,a,b]

theorem sourceGuardPolynomial_ne_zero : sourceGuardPolynomial≠0 := by
  obtain ⟨z,one,center,good⟩ := exists_good_weights
  intro eq
  have e := sourceGuardPolynomial_eval z
  rw [eq,map_zero,normalized_fix z ⟨one,center⟩] at e
  exact good e.symm

theorem closure_regularSources : closure regularSources = normalizedSources := by
  have closed : IsClosed normalizedSources := (isClosed_eq (continuous_apply 34) continuous_const).inter
    (isClosed_eq ((continuous_apply 0).add (continuous_apply 1)) continuous_const)
  apply le_antisymm (closure_minimal (fun _ h => h.1) closed)
  let A := {y : Fin 35→ℝ | MvPolynomial.eval y sourceGuardPolynomial ≠ 0}
  have den : Dense A := by
    intro y
    by_contra missing
    apply sourceGuardPolynomial_ne_zero
    apply Dimension.zero_of_vanish_on_open _ isClosed_closure.isOpen_compl ⟨y,missing⟩
    intro z hz
    by_contra nz
    exact hz (subset_closure (show z∈A from nz))
  have cont : Continuous (normalizeWeights (K:=ℝ)) := by
    apply continuous_pi; intro i
    by_cases a : i=34 <;> by_cases b : i=1 <;> simp [normalizeWeights,a,b] <;> fun_prop
  have img : (normalizeWeights (K:=ℝ)) '' A ⊆ regularSources := by
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨normalized_mem z,(sourceGuardPolynomial_eval z) ▸ hz⟩
  intro z hz
  rw [← normalized_fix z hz]
  exact closure_mono img (image_closure_subset_closure_image cont ⟨z,den z,rfl⟩)

def wireVector (z : Fin 35→ℝ) (i : Fin 33) : ℝ :=
  (Rank32.wire .product20 (fun i=>C (z i)) X).coeff i

private theorem wireVector_cont : Continuous wireVector := by
  apply continuous_pi
  intro i
  let g : (MvPolynomial (Fin 35) ℝ)[X] :=
    Rank32.wire .product20 (fun j=>C (MvPolynomial.X j)) X
  have e (z : Fin 35→ℝ) : wireVector z i = MvPolynomial.eval z (g.coeff i) := by
    have m := map_wire_polys (MvPolynomial.eval z) (fun j=>MvPolynomial.X j)
    change g.map (MvPolynomial.eval z) = _ at m
    rw [← coeff_map,m]
    simp [wireVector]
  simp_rw [e]
  exact MvPolynomial.continuous_eval _

def sixBOutputs : Set (Fin 33→ℝ) :=
  {y | ∃ p : ℝ[X], p.natDegree≤32 ∧ p.coeff 32=1 ∧ p.coeff 31=0 ∧
    (∃ f : SixCoordinates, SixAccepts p f) ∧ ∀ i : Fin 33, y i=p.coeff i}

theorem centered_image : centeredBOutputs = wireVector '' normalizedSources := by
  ext y
  constructor
  · rintro ⟨z,one,center,e⟩
    exact ⟨z,⟨one,center⟩,(funext e).symm⟩
  · rintro ⟨z,⟨one,center⟩,rfl⟩
    exact ⟨z,one,center,fun _=>rfl⟩

theorem six_image : sixBOutputs = wireVector '' regularSources := by
  ext y
  constructor
  · rintro ⟨p,hp,hm,hc,six,coords⟩
    obtain ⟨z,e,good⟩ := (regular_product20_iff_six p hp hm hc).mpr six
    have ⟨one,center⟩ := wire_heads z
    rw [← e] at one center
    have h := one.symm.trans hm
    rw [h,one_mul,hc] at center
    exact ⟨z,⟨⟨h,by linarith only [center]⟩,good⟩,funext fun i=>by rw [coords i,e]; rfl⟩
  · rintro ⟨z,⟨⟨hm,hc⟩,good⟩,rfl⟩
    let p := Rank32.wire .product20 (fun i=>C (z i)) X
    have d : p.natDegree≤32 := Rank32.wire_degree _ _
    obtain ⟨one,center⟩ := wire_heads z
    have e : p.coeff 32=1 := one.trans hm
    have f : p.coeff 31=0 := by simpa only [hc,mul_zero] using center
    exact ⟨p,d,e,f,(regular_product20_iff_six p d e f).mp ⟨z,rfl,good⟩,fun _=>rfl⟩

/-- All four inverse guards may be imposed when taking the coefficient
closure of the monic centered product20 chart. This follows from a
nonzero polynomial on its actual raw parameter plane. -/
theorem closure_sixBOutputs : closure sixBOutputs = closure centeredBOutputs := by
  rw [six_image,centered_image]
  apply le_antisymm (closure_mono (Set.image_mono (fun _ h=>h.1)))
  apply closure_minimal _ isClosed_closure
  rw [← closure_regularSources]
  exact image_closure_subset_closure_image wireVector_cont

/-- The seventeen-coordinate side of the regular exact-membership theorem. -/
def RegularEffective (p : ℝ[X]) : Prop := ∃ x : BPoint, StrongAt x p ∧ x.rem p=0

theorem regular_effective_iff_six (p : ℝ[X]) (hp : p.natDegree≤32) (hm : p.coeff 32=1)
    (hc : p.coeff 31=0) : RegularEffective p ↔ ∃ f : SixCoordinates, SixAccepts p f := by
  constructor
  · rintro ⟨x,good,hit⟩; exact ⟨x.free,(recovers_witness x p good hit).1⟩
  · rintro ⟨f,pass⟩; exact ⟨sixPoint p f,accepted_strong p f pass,accepted_rem p hp hm hc f pass⟩

theorem regular_product20_iff_effective (p : ℝ[X]) (hp : p.natDegree≤32) (hm : p.coeff 32=1)
    (hc : p.coeff 31=0) : RegularProduct20 p ↔ RegularEffective p :=
  (regular_product20_iff_six p hp hm hc).trans (regular_effective_iff_six p hp hm hc).symm

theorem regular_product20_guarded (p : ℝ[X]) (hp : p.natDegree≤32) (hm : p.coeff 32=1)
    (hc : p.coeff 31=0) (good : RegularProduct20 p) : GuardedProduct20 p :=
  (guarded_product20_iff p hm hc).mpr
    (effective_of_six p hp hm hc ((regular_product20_iff_six p hp hm hc).mp good))

#print axioms middle_rows
#print axioms constant_rows
#print axioms regular_effective_iff_six
#print axioms regular_product20_iff_six
#print axioms regular_product20_iff_effective
#print axioms regular_product20_guarded
#print axioms sourceGuardPolynomial_ne_zero
#print axioms closure_regularSources
#print axioms closure_sixBOutputs
#print axioms closure_guardedBOutputs
#print axioms guarded_product20_iff
#print axioms c1_zero_iff
#print axioms zero_iff_seventeen
#print axioms product20_gives_zero_remainder
#print axioms computes_of_peel_zero
#print axioms bModel_iff
#print axioms two_products
#print axioms affine_rows_iff

end
end MultiplicationBudget.Degree32BLinear
