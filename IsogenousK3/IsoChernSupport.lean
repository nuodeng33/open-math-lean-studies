import IsoChernRealization
import IsoSupport

/-! Relate detection on the first Chern image to detection on integral
Chow divisors using the structure-sheaf filtration. Produce a single
integral codimension-three cycle, simultaneously for all lattice tests. -/
noncomputable section
namespace IsoChern
open AlgebraicGeometry IsoSupport

namespace Triple
def axes : Triple →+ (ℚ × ℚ × ℚ) where
  toFun v := (x v, y v, z v)
  map_zero' := rfl
  map_add' _ _ := rfl

end Triple

namespace Space
variable {I K B : Type*} [CommRing K] [CommRing B] [Algebra ℚ B]
  {X : Scheme} {κ : X.Modules → K} {S : Space K B}
  (D : Comparison κ S.ch) (e : I → S.Eval)

def divisors : Chow X 1 →+ (I → ℚ × ℚ × ℚ) :=
  AddMonoidHom.pi fun i => Triple.axes.comp ((e i).ev.toAddMonoidHom.comp (D.rat 1))

def cycles : Cycle X 3 →+ (I → ℚ) :=
  AddMonoidHom.pi fun i =>
    (e i).read.toAddMonoidHom.comp ((D.rat 3).comp (classOf X 3))

theorem rank_one_zero (S : Space K B) : S.ch 1 1 = 0 := by
  apply self_neg_zero
  simpa only [map_one, pow_one, neg_one_mul] using S.sign 1 1

/-- Reduce the rank integrally before taking the symbol. -/
theorem first_lift (full : ∀ k, k ∈ F κ 0) (u : K) :
    ∃ z : Chow X 1, D.rat 1 z = S.ch 1 u := by
  let v := u - (S.rank u : K)
  have e0 : S.ch 0 v = 0 := by
    unfold v
    rw [S.ch_rank]
    simp
  have e1 : S.ch 1 v = S.ch 1 u := by
    unfold v
    rw [map_sub, ← zsmul_one, map_zsmul, rank_one_zero, smul_zero, sub_zero]
  have h := D.ascend 0 (by decide) (principal_zero κ) (free_zero X) (full v) e0
  obtain ⟨z,_,hz⟩ := D.head 1 h
  exact ⟨classOf X 1 z, hz.trans e1⟩

theorem detect (full : ∀ k, k ∈ F κ 0) (h : Function.Injective (divisors D e)) :
    DetectDivisors e := by
  intro u hu
  obtain ⟨z,hz⟩ := first_lift D full u
  have hzero : z = 0 := by
    apply h
    rw [map_zero]
    funext i
    change Triple.axes ((e i).ev (D.rat 1 z)) = 0
    rw [hz, hu, map_zero]
  rw [← hz, hzero, map_zero]

theorem no_divisor_torsion (h : Function.Injective (divisors D e)) :
    TorsionFree (Chow X 1) :=
  torsionFree_of_injection (divisors D e) h (torsionFree_of_unique _)

namespace Twist.Copies
open IsoMukai
variable {R T : Type*} [AddCommGroup R] [Module ℤ R] [CommRing T]
  {W : S.Twist T} (C : W.Copies)
  {e : Index R → S.Eval} {t : ∀ i, W.Realization (e i)}
  {b : R →ₗ[ℤ] R →ₗ[ℤ] ℤ} {P : Kernel R} {s d : ℤ} {j : Bool}

theorem cycle (hs : s ≠ 0) (full : ∀ k, k ∈ IsoSupport.F κ 0)
    (p₁ : PrincipalStep κ 1) (p₂ : PrincipalStep κ 2)
    (detect₁ : Function.Injective (divisors D e)) (free₂ : TorsionFree (Chow X 2))
    (h : Induces b s d j P) (p : C.Pullback t P) :
    C.pair.x ∈ IsoSupport.F κ 3 ∧ ∃ z : Cycle X 3,
      C.pair.x - realize κ 3 z ∈ IsoSupport.F κ 4 ∧
      cycles D e z = Cross.values s d (series b) := by
  obtain ⟨low,read⟩ := C.result hs (detect D e full detect₁) h p
  obtain ⟨h₃,z,h₄,hz⟩ := D.three _ (full _) p₁ p₂ (no_divisor_torsion D e detect₁) free₂ low
  refine ⟨h₃,z,h₄,?_⟩
  change reg e (D.rat 3 (classOf X 3 z)) = _
  rw [hz, read]

end Twist.Copies
end Space
end IsoChern
