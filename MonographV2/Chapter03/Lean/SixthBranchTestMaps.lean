import SixthBranchSpecialize
import SixthBranchTruncated

/-! Relate the two sample maps to the chart substitutions over arbitrary
rational algebras. Neither translation is made after dropping Z. -/
namespace MF25.ReflectionSixthPacket.Source.Calc
open RatJet MultiplicationBudget Lift Lift.Poly Lift.Poly.Weighted Sample MvPolynomial
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 34000

variable {K : Type} [Field K]

def mode (μ : NormalB.Labels K) (b : Bool) : B K →+* Polynomial (Plane K) :=
  if b then shiftMap (3*μ 30/8) (μ 30/16) else testMap firstWeight

theorem test_ind (w : Column ℕ) (i : Fin 11) :
    testMap (K:=K) w (X i.castSucc)=Polynomial.X^w i*Polynomial.C (X i) := by
  rw [testMap,eval₂Hom_X',fill,Fin.lastCases_castSucc]
  rfl

theorem test_C (w : Column ℕ) (c : K) : testMap w (C c)=Polynomial.C (C c) :=
  eval₂Hom_C _ _ _

theorem test_Z (w : Column ℕ) : testMap (K:=K) w (X 11)=Polynomial.X := by
  rw [testMap,eval₂Hom_X']
  rfl

theorem mode_C (μ : NormalB.Labels K) (b : Bool) (c : K) :
    mode μ b (C c)=Polynomial.C (C c) := by
  cases b
  · exact test_C _ _
  · rw [mode,ite_eq_left rfl,shiftMap,RingHom.comp_apply,eval₂Hom_C,test_C]

theorem mode_Z (μ : NormalB.Labels K) (b : Bool) : mode μ b (X 11)=Polynomial.X := by
  cases b
  · exact test_Z _
  · rw [mode,ite_eq_left rfl,shiftMap,RingHom.comp_apply,eval₂Hom_X']
    exact test_Z _

theorem test_shift (a b : K) (i : Fin 11) :
    shiftMap a b (X i.castSucc)=
      shift (Polynomial.C (C a)) (Polynomial.C (C b))
        (raised secondWeight Polynomial.X (Polynomial.C ∘ (X : Column (Plane K)))) Polynomial.X i := by
  rw [shiftMap,RingHom.comp_apply,eval₂Hom_X',fill,Fin.lastCases_castSucc]
  simp only [shift,Function.comp_apply,raised]
  split_ifs <;> simp only [map_add,map_mul,test_C,test_Z,test_ind]

variable {A : Type} [CommRing A] [Algebra ℚ A] [CharZero K]

theorem mode_coordinates (μ : NormalB.Labels K) (b : Bool) (f : Polynomial (Plane K) →+* A) :
    f ∘ mode μ b ∘ X ∘ Fin.castSucc =
      chart b (((f.comp Polynomial.C).comp C) ∘ μ) (f Polynomial.X) ((f.comp Polynomial.C) ∘ X) := by
  let γ : K →+* A := (f.comp Polynomial.C).comp C
  have e₀ : γ (3*μ 30/8)=algebraMap ℚ A (3/8)*γ (μ 30) := by
    rw [show 3*μ 30/8=algebraMap ℚ K (3/8)*μ 30 by norm_num;ring,map_mul,γ.map_rat_algebraMap]
  have e₆ : γ (μ 30/16)=algebraMap ℚ A (1/16)*γ (μ 30) := by
    rw [show μ 30/16=algebraMap ℚ K (1/16)*μ 30 by norm_num;ring,map_mul,γ.map_rat_algebraMap]
  funext j
  cases b
  · change f (testMap firstWeight (X j.castSucc))=f Polynomial.X^firstWeight j*f (Polynomial.C (X j))
    rw [test_ind,map_mul,map_pow]
  · change f (shiftMap (3*μ 30/8) (μ 30/16) (X j.castSucc))=
      shift (algebraMap ℚ A (3/8)*γ (μ 30)) (algebraMap ℚ A (1/16)*γ (μ 30))
        (raised secondWeight (f Polynomial.X) ((f.comp Polynomial.C) ∘ X)) (f Polynomial.X) j
    rw [test_shift,←e₀,←e₆]
    simp only [shift,raised,Function.comp_apply,γ,RingHom.comp_apply]
    split_ifs <;> simp only [map_add,map_mul,map_pow]

theorem read_initial (ψ : Plane K →+* A) (b : ℕ → K) (p : RP) :
    evalR 42 (pack ((ψ.comp C) ∘ b) (ψ ∘ X)) p=ψ (initial b p) := by
  let g : Plane K →ₐ[ℚ] A := {ψ with commutes' := ψ.map_rat_algebraMap}
  change _=g (evalR 42 (pack (C ∘ b) X) p)
  rw [evalR_naturality,pack_map]
  rfl

#print axioms mode_C
#print axioms mode_Z
#print axioms mode_coordinates
#print axioms read_initial
end
end MF25.ReflectionSixthPacket.Source.Calc
