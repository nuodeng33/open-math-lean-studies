import CompensationRoots
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic

/-! A common place for the original root. The leading coefficient of Phi
is absorbed into the root, so the argument works in the integer ring. -/
namespace StructureCompetition.Physical45.CompensationRoots.SevenPlace
open Polynomial Algebra
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 800000

abbrev K := ZMod 421
theorem prime421 : Nat.Prime 421 := by norm_num
instance : Fact (Nat.Prime 421) := ⟨prime421⟩

def aux : ℤ[X] :=
  C 1 * X^3 + C 43209863 * X^2 + C 4015635887488632 * X + C 722693948599622982933726

theorem aux_monic : aux.Monic := by
  unfold aux Monic
  exact leadingCoeff_cubic one_ne_zero

theorem aux_irreducible : Irreducible aux := by
  have deg : aux.natDegree = 3 := natDegree_cubic one_ne_zero
  rw [aux_monic.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) deg.le,
    roots_eq_zero_iff_not_isRoot aux_monic.ne_zero]
  intro n hr
  have e : n^3 + 43209863*n^2 + 4015635887488632*n + 722693948599622982933726 = 0 := by
    simpa [IsRoot,aux] using hr
  have h : ∀ x : ZMod 7, x^3+43209863*x^2+4015635887488632*x+722693948599622982933726 ≠ 0 :=
    by decide +kernel
  apply h (n : ZMod 7)
  simpa only [Int.cast_add,Int.cast_pow,Int.cast_mul,Int.cast_ofNat,Int.cast_zero] using congrArg (Int.cast : ℤ → ZMod 7) e

abbrev O := integralClosure ℤ ℝ

theorem aux_real {y : ℝ} (hp : Phi y = 0) : aeval (68474599*y) aux = 0 := by
  simp only [aux,map_add,map_mul,map_pow,aeval_C,aeval_X]
  norm_num
  unfold Phi at hp
  linear_combination 68474599^2*hp

def gen {y : ℝ} (hp : Phi y = 0) : O := ⟨68474599*y,aux,aux_monic,aux_real hp⟩

theorem gen_eval {y : ℝ} (hp : Phi y = 0) : aeval (gen hp) aux = 0 := by
  apply Subtype.ext
  exact (aeval_algHom_apply O.val (gen hp) aux).symm.trans (aux_real hp)

theorem gen_min {y : ℝ} (hp : Phi y = 0) :
    minpoly ℤ (gen hp) = aux := by
  have hi : IsIntegral ℤ (gen hp) := ⟨aux,aux_monic,gen_eval hp⟩
  exact eq_of_monic_of_associated (minpoly.monic hi) aux_monic
    ((minpoly.irreducible hi).associated_of_dvd aux_irreducible
      (minpoly.isIntegrallyClosed_dvd hi (gen_eval hp)))

theorem reduce_gen {y : ℝ} (hp : Phi y = 0) :
    ∃ Q : Ideal O, Q.IsMaximal ∧ (421:O) ∈ Q ∧ (gen hp - 328) ∈ Q := by
  have hi : IsIntegral ℤ (gen hp) := ⟨aux,aux_monic,gen_eval hp⟩
  let A := Algebra.adjoin ℤ ({gen hp} : Set O)
  let e := minpoly.equivAdjoin hi
  have h : (minpoly ℤ (gen hp)).eval₂ (Int.castRingHom K) 328 = 0 := by
    rw [gen_min]
    simp [aux]
    decide
  let r : A →+* K := (AdjoinRoot.lift (Int.castRingHom K) 328 h).comp e.symm.toRingEquiv.toRingHom
  have hs : Function.Surjective r := by
    intro u
    obtain ⟨n,hn⟩ := ZMod.intCast_surjective u
    exact ⟨(n : A),by rw [map_intCast]; exact hn⟩
  let := RingHom.ker_isMaximal_of_surjective (R:=A) (K:=K) r hs
  let : Algebra.IsIntegral A O := Algebra.IsIntegral.tower_top ℤ
  have hi' : Function.Injective (algebraMap A O) := Subtype.val_injective
  obtain ⟨Q,hQ,he⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S:=O)
    (RingHom.ker r) (by rw [(RingHom.injective_iff_ker_eq_bot _).mp hi']; exact bot_le)
  have lift (a : A) (ha : r a = 0) : (a : O) ∈ Q := by
    apply (Ideal.mem_under (A:=A) (P:=Q)).mp
    rw [he]
    exact ha
  refine ⟨Q,hQ,lift (421:A) ?_,?_⟩
  · rw [map_ofNat]
    decide
  let t := e (AdjoinRoot.root (minpoly ℤ (gen hp)))
  have ht : (t : O) = gen hp := by simp [t,e]
  rw [← ht]
  apply lift (t-328)
  rw [map_sub,map_ofNat]
  simp [r,t]

#print axioms aux_irreducible
#print axioms gen_min
#print axioms reduce_gen
end
end StructureCompetition.Physical45.CompensationRoots.SevenPlace
