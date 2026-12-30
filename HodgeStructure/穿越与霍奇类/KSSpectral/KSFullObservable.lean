import KSFullBand
import Mathlib.Tactic.Abel

namespace KSClifford
open Finset KSSpectrum
open scoped Matrix
variable {K I N : Type*} [Field K] [Fintype N]

def sq4 (A : Mat K N) : Tensor K N :=
 fun a b c d => A a b * A c d - A a c * A b d + A a d * A b c

def con (q : Tensor K N) (B : Mat K N) : Mat K N :=
  Matrix.of fun a b => ∑ i, ∑ j, q a b i j * B i j

theorem conSquare (M B : Mat K N) (hM : Mᵀ = -M) (hB : Bᵀ = -B) :
    con (sq4 M) B =
      (-(M * B).trace) • M + (2:K) • (M * B * M) := by
  have hM' : ∀ i j, M i j = - M j i := fun i j => congrFun (congrFun hM j) i
  have hB' : ∀ i j, B i j = - B j i := fun i j => congrFun (congrFun hB j) i
  have diag (a b : N) : ∑ i, ∑ j, (M a b * M i j) * B i j =
    (-(M * B).trace) * M a b := by
    simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,← sum_neg_distrib,sum_mul]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [hB' j i]
    ring
  have edge (a b : N) : ∑ i, ∑ j, (M a i * M b j) * B i j =
      -(M * B * M) a b := by
    simp only [Matrix.mul_apply,sum_mul,← sum_neg_distrib]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [hM' j b]
    ring
  have other (a b : N) : ∑ i, ∑ j, (M a j * M b i) * B i j =
      (M * B * M) a b := by
    simp only [Matrix.mul_apply,sum_mul]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [hM' i b,hB' i j]
    ring
  ext a b
  simp only [con,Matrix.of_apply,sq4,add_mul,sub_mul,sum_add_distrib,sum_sub_distrib,
    Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,diag,edge,other]
  ring


theorem conAdd (q : Tensor K N) (A B : Mat K N) :
    con q (A + B) = con q A + con q B := by
  ext a b
  simp only [con,Matrix.of_apply,Matrix.add_apply,mul_add,sum_add_distrib]

theorem conScale (q : Tensor K N) (A : Mat K N) (s : K) :
    con q (s • A) = s • con q A := by
  ext a b
  simp only [con,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

def observe (q : Tensor K N) (d : Mat K N) : Module.End K (Mat K N) where
  toFun A := -con q (d * A) * d
  map_add' := by intro A B; simp only [mul_add,conAdd,neg_add,add_mul]
  map_smul' := by
    intro s A
    simp only [mul_smul_comm,conScale,neg_mul,smul_neg,smul_mul_assoc,RingHom.id_apply]

def part (χ d : Mat K N) : Module.End K (Mat K N) where
  toFun A := A - χ * (d * A)ᵀ
  map_add' := by
    intro A B
    simp only [mul_add,Matrix.transpose_add]
    abel
  map_smul' := by
    intro s A
    simp only [mul_smul_comm,Matrix.transpose_smul,RingHom.id_apply,smul_sub]

/-- No choice of axes is made during recovery. -/
def decoder (m : ℕ) (q : Tensor K N) (χ d : Mat K N) : Module.End K (Mat K N) :=
  (normalize K (Fintype.card N) m)⁻¹ •
    ((poly (observe q d) (roots K m)).comp (part χ d))

namespace System
variable [DecidableEq N] [Fintype I] (F : System K I N)

def omega (a b c d : N) : K :=
   ∑ i, (F.ν i)⁻¹ * sq4 (F.P i) a b c d

theorem conOmega (B : Mat K N) :
  con F.omega B = ∑ i, (F.ν i)⁻¹ • con (sq4 (F.P i)) B := by
  ext a b
  simp only [con,Matrix.of_apply,omega,Matrix.sum_apply,Matrix.smul_apply,
    smul_eq_mul,sum_mul,mul_sum,mul_assoc]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_comm

theorem formula (A : Mat K N) (hA : F.good A) :
    observe F.omega F.dual A = (F.signal + band F.reflect) A := by
  change -con F.omega (F.dual * A) * F.dual = _
  simp only [conOmega,LinearMap.add_apply,signal_apply,band_apply,reflectApply,
    conSquare _ _ (F.skewP _) hA, smul_sum,←sum_neg_distrib,←sum_add_distrib,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  simp only [smul_mul_assoc,neg_mul,add_mul,neg_add,smul_add,smul_neg,
    smul_smul,neg_smul,neg_neg]
  rw [← Matrix.mul_assoc (F.P i) F.dual A, F.recoverAxis,
      Matrix.mul_assoc (F.E i * A), F.recoverAxis]
  rw [mul_comm (F.ν i)⁻¹ (2:K)]

variable [CharZero K] [DecidableEq I]

theorem identity_unscaled (A : Mat K N) :
    (Fintype.card N:K) • poly (observe F.omega F.dual) (roots K (Fintype.card I))
       (F.symmPart A) = normalize K (Fintype.card N) (Fintype.card I) • F.signal A := by
  have h := transport _ _ F.good (fun _ _ => F.goodSub) (fun t _ => F.goodSmul t)
     F.preserved F.formula _ (F.goodSymm A) (roots K (Fintype.card I))
  rw [h.1,isolate F.reflect F.involutions F.commuting _ F.signal F.signal_sq
       F.post F.pre, F.signalSymm,smul_smul,normalize,mul_comm]

theorem projection (hr : 4 < Fintype.card N) (A : Mat K N) :
    decoder (Fintype.card I) F.omega F.χ F.dual A =
      (Fintype.card N:K)⁻¹ • F.signal A := by
  have hn : (Fintype.card N:K) ≠ 0 := by
    exact_mod_cast (show Fintype.card N ≠ 0 by omega)
  rw [decoder,LinearMap.smul_apply,LinearMap.comp_apply]
  change _ • poly _ _ (F.symmPart A) = _
  have h := F.identity_unscaled A
  have hw := normalize_ne (K := K) _ (Fintype.card I) hr
  rw [←inv_smul_smul₀ hn (poly _ _ (F.symmPart A)), h, smul_comm, inv_smul_smul₀ hw]

theorem fixed (hr : 4 < Fintype.card N) (i : I) :
    decoder (Fintype.card I) F.omega F.χ F.dual (F.E i) = F.E i := by
  have hn : (Fintype.card N:K) ≠ 0 := by
    exact_mod_cast (show Fintype.card N ≠ 0 by omega)
  rw [F.projection hr,F.signal_axis,inv_smul_smul₀ hn]

theorem decoder_range (hr : 4 < Fintype.card N) (A : Mat K N) :
    A ∈ LinearMap.range (decoder (Fintype.card I) F.omega F.χ F.dual) ↔
       ∃ v : I → K, A = ∑ i, v i • F.E i := by
  constructor
  · rintro ⟨B,rfl⟩
    refine ⟨fun i => (Fintype.card N:K)⁻¹ * ((F.ν i)⁻¹ * (F.E i * B).trace),?_⟩
    rw [F.projection hr,F.signal_apply,smul_sum]
    simp only [smul_smul]
  · rintro ⟨v,rfl⟩
    refine ⟨∑ i, v i • F.E i,?_⟩
    rw [map_sum]
    simp only [map_smul,F.fixed hr]

end System
end KSClifford
