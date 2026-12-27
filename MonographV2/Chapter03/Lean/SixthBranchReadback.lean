import SixthBranchExpected
import SixthBranchTestMaps

/-! From the checked equality with a formal root letter, pass to the
quadratic algebra over a truncated polynomial ring and read one side. -/
namespace MF25.ReflectionSixthPacket.Source.Calc
open RatJet MultiplicationBudget Lift Lift.Poly Lift.Poly.Weighted Sample MvPolynomial
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 35000

variable {K A : Type} [Field K] [CharZero K] [CommRing A]

theorem cut_nontrivial [Nontrivial A] (n : ℕ) : Nontrivial (Cut A n) := by
  refine ⟨trunc A n 0,trunc A n 1,?_⟩
  intro h
  have e := Sample.coeff_eq h 0 (Nat.zero_le n)
  rw [Polynomial.coeff_zero,Polynomial.coeff_one,ite_eq_left rfl] at e
  exact zero_ne_one e

def radical (v : A) : QuadraticAlgebra A v 0 := ⟨0,1⟩

theorem radical_square (v : A) : (radical v)^2=algebraMap A (QuadraticAlgebra A v 0) v := by
  ext <;> simp [pow_two,radical]

theorem radical_mul (v z : A) :
    algebraMap A (QuadraticAlgebra A v 0) z*radical v=QuadraticAlgebra.mk 0 z := by
  ext <;> simp [radical]

theorem side_radical (i : Fin 11) (d : ℕ) (v z r : A) :
    let l := algebraMap A (QuadraticAlgebra A v 0)
    side i ((if i.val=5 ∨ i.val=8 then 1 else (l z)^2*radical v)*(l z)^d*l r)=
      z^cost i*(r*z^d) := by
  dsimp only
  rw [←map_pow,←map_pow,radical_mul]
  unfold side cost
  split_ifs
  · rw [one_mul,←map_mul,pow_zero,one_mul,mul_comm r]
    rfl
  · rw [mul_assoc,←map_mul]
    change 0*0+z^2*(z^d*r)+0*z^2*0=z^2*(r*z^d)
    ring

variable [Algebra ℚ A] [Nontrivial A]

theorem read_local {a : Plan} (h : a.Sound) {i : Fin 11} {d : ℕ} {p : RP}
    (q : wins a i d p=true) (μ : NormalB.Labels K) (hm : μ 29=1)
    (f : Polynomial (Plane K) →+* A) (hz : f Polynomial.X^(d+cost i+1)=0) :
    let v := f (Polynomial.C (X 4))
    let z := f Polynomial.X
    side i (localRow μ (f.comp (mode μ a.b)) v (z^2) i)=
      z^cost i*(f (Polynomial.C (initial (Labels.six μ) p))*z^d) := by
  let v := f (Polynomial.C (X 4))
  let z := f Polynomial.X
  let l := algebraMap A (QuadraticAlgebra A v 0)
  let g := l.comp f
  let ψ := g.comp Polynomial.C
  let γ := ψ.comp C
  have h₀ : (l z)^(d+cost i+1)=0 := by rw [←map_pow,show z^(d+cost i+1)=0 from hz,map_zero]
  have hw : (radical v)^2=(ψ ∘ X) 4 := radical_square v
  have he := wins_read h q γ μ hm (l z) (radical v) (ψ ∘ X) hw h₀
  rw [show γ=ψ.comp C from rfl,read_initial] at he
  have e₁ : l.comp ((f.comp (mode μ a.b)).comp C)=γ :=
    RingHom.ext (fun c => congrArg (l.comp f) (mode_C μ a.b c))
  have e₂ : l ∘ (f.comp (mode μ a.b)) ∘ X ∘ Fin.castSucc =
      chart a.b (γ ∘ μ) (l z) (ψ ∘ X) := mode_coordinates μ a.b g
  have e₃ : l ((f.comp (mode μ a.b)) (X 11))=l z :=
    congrArg (l.comp f) (mode_Z μ a.b)
  have e₄ : QuadraticAlgebra.mk 0 (z^2)=(l z)^2*radical v :=
    (radical_mul v (z^2)).symm.trans (congrArg (·*radical v) (map_pow l z 2))
  change side i (localRow μ (f.comp (mode μ a.b)) v (z^2) i)=
    z^cost i*(f (Polynomial.C (initial (Labels.six μ) p))*z^d)
  unfold localRow
  rw [e₁,e₂,e₃,e₄,he]
  exact side_radical _ _ _ _ _

theorem test_of_wins {a : Plan} (h : a.Sound) {i : Fin 11} {d : ℕ} {p : RP}
    (q : wins a i d p=true) (μ : NormalB.Labels K) (hm : μ 29=1) :
    residueTest μ (mode μ a.b) i d (initial (Labels.six μ) p) := by
  let _ : Nontrivial (Cut (Plane K) (d+cost i)) := cut_nontrivial _
  exact read_local h q μ hm (trunc (Plane K) (d+cost i)) (nil _)

#print axioms cut_nontrivial
#print axioms side_radical
#print axioms read_local
#print axioms test_of_wins
end
end MF25.ReflectionSixthPacket.Source.Calc
