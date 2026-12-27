import FirstPoleGradedPair

/-! The first variation can be zero in the target. Its residue still
has sixteen independent even labels, including the constant. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 20000

open MultiplicationBudget.BReflection.QuarterRank
variable {E : Type} [Field E] [CharZero E] {D : IntermediateField ℚ E}

def written (D : IntermediateField ℚ E) (P : E[X]) : Prop :=
  ∀ j, P.coeff j∈D

namespace written
variable {P Q : E[X]}

theorem add (p : written D P) (q : written D Q) : written D (P+Q) := by
  intro i
  rw [coeff_add]
  exact D.add_mem (p i) (q i)

theorem sub (p : written D P) (q : written D Q) : written D (P-Q) := by
  intro i
  rw [coeff_sub]
  exact D.sub_mem (p i) (q i)

theorem mul (p : written D P) (q : written D Q) : written D (P*Q) := by
  intro i
  rw [coeff_mul]
  exact D.sum_mem (fun _ _ => D.mul_mem (p _) (q _))

theorem const {u : E} (h : u∈D) : written D (C u) := by
  intro i
  rw [coeff_C]
  split
  · exact h
  exact D.zero_mem

theorem capped {n : ℕ} (hp : P.natDegree≤n)
    (h : ∀ i, i≤n → P.coeff i∈D) : written D P := by
  intro i
  rcases le_or_gt i n with hi|hi
  · exact h i hi
  rw [coeff_eq_zero_above hp hi]
  exact D.zero_mem

theorem leading {n : ℕ} (hp : P.Monic) (hn : P.natDegree=n)
    (h : ∀ i, i<n → P.coeff i∈D) : written D P := by
  refine capped hn.le ?_
  intro i hi
  rcases hi.eq_or_lt with rfl|e
  · rw [←hn,hp.coeff_natDegree]
    exact D.one_mem
  exact h i e

theorem quadratics {a : E} (ha : a∈D) (p : written D P)
    (hq : ∀ i, 2 < i → Q.coeff i=a*P.coeff i)
    (low : ∀ i, i≤2 → Q.coeff i∈D) : written D Q := by
  intro i
  rcases le_or_gt i 2 with hi|hi
  · exact low i hi
  rw [hq i hi]
  exact D.mul_mem ha (p i)

end written

variable {K : Type} [Field K] [Algebra PencilField K]
    {A : ValuationSubring K} [CharZero (ResidueField A)]

theorem sixteen (hc : CenteredAtZero A.valuation)
    (x : AffineB.Fiber (target K dst₁)) (ω : K) :
    AlgebraicIndependent ℚ (fun i : Fin 16 =>
      (shadow A ω (AffineB.F x.val) 0).coeff i.val) := by
  let f (i : Fin 16) : Fin 31 := ⟨2*i.val,by omega⟩
  have inj : Function.Injective f := by
    intro i j h
    have hv : 2*i.val=2*j.val := congrArg Fin.val h
    exact Fin.ext (by omega)
  have e : (fun i : Fin 16 => (shadow A ω (AffineB.F x.val) 0).coeff i.val) =
      (fun i : Fin 31 => red A (constants K i)) ∘ f := by
    funext i
    change _=red A (constants K (f i))
    rw [shadow_coeff,add_zero,view,←target_readout A x (f i)]
    change layer A ω (2*i.val) _=layer A (parameter K) (2*i.val) _
    rw [layer_even _ _ (by omega : (2*i.val)%2=0),layer_even _ _ (by omega : (2*i.val)%2=0)]
  rw [e]
  exact (residual_labels hc).comp f inj

theorem even_few (hc : CenteredAtZero A.valuation)
    (x : AffineB.Fiber (target K dst₁)) (ω : K) {n : ℕ}
    (z : Fin n → ResidueField A) (hn : n<16)
    (h : written (IntermediateField.adjoin ℚ (Set.range z)) (shadow A ω (AffineB.F x.val) 0)) :
    False := by
  have b := (readout_rank (sixteen hc x ω) (fun j => h j.val)).trans (rank_range_le z)
  exact (not_le.mpr hn) (by exact_mod_cast b)

#print axioms written.leading
#print axioms written.quadratics
#print axioms sixteen
#print axioms even_few
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
