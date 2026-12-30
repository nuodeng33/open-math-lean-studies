import KSFullCovariant

namespace KSClifford
open Finset
open scoped Matrix

variable {K I N : Type*} [Field K] [Fintype N]

theorem evaluate₂ (B P : Mat K N) (x y : N → K) :
    read₂ P (Bᵀ *ᵥ x) (Bᵀ *ᵥ y) = read₂ (B * P * Bᵀ) x y := by
  rw [read₂,read₂,← Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,
     Matrix.dotProduct_mulVec x B,Matrix.mulVec_transpose]

def scales (B : Mat K N) (s : K) (q : Tensor K N) :=
  ∀ u v w x, read₄ q (Bᵀ *ᵥ u) (Bᵀ *ᵥ v) (Bᵀ *ᵥ w) (Bᵀ *ᵥ x) = s * read₄ q u v w x

theorem composeScale {B D : Mat K N} {s t : K} {q : Tensor K N}
    (hB : scales B s q) (hD : scales D t q) : scales (B*D) (s*t) q := by
  intro u v w x
  simp only [Matrix.transpose_mul,← Matrix.mulVec_mulVec]
  rw [hD,hB]
  ring

theorem linearScale {B : Mat K N} {s : K} {q r : Tensor K N} (a b : K)
    (hq : scales B s q) (hr : scales B s r) :
    scales B s (fun i j k l => a*q i j k l + b*r i j k l) := by
  intro u v w x
  rw [read₄_linear,read₄_linear,hq,hr]
  ring

theorem quadraticScale {B P : Mat K N} {s : K} (h : B * P * Bᵀ = s • P) :
    scales B (s^2) (sq4 P) := by
  intro u v w x
  simp only [read₄_square,evaluate₂,h]
  simp only [read₂,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul]
  ring

namespace System
variable [DecidableEq N] [Fintype I] (F : System K I N)

theorem reflectionSum (a f g : I → K) (u v : K)
    (hu : u = ∑ i, a i * f i) (hv : v = ∑ i, a i * g i) :
    ∑ i, (F.ν i)⁻¹ * ((2*F.ν i*a i*u - F.dot a a*f i) *
                         (2*F.ν i*a i*v - F.dot a a*g i)) =
      F.dot a a ^ 2 * ∑ i, (F.ν i)⁻¹ * (f i * g i) := by
  have e (i : I) :
      (F.ν i)⁻¹ * ((2*F.ν i*a i*u - F.dot a a*f i) * (2*F.ν i*a i*v - F.dot a a*g i)) =
      4 * (u*v) * (F.ν i * a i * a i) - 2 * F.dot a a * u * (a i * g i)
        - 2 * F.dot a a * v * (a i * f i) + F.dot a a ^ 2 * ((F.ν i)⁻¹ * (f i * g i)) := by
    have h := F.nz i
    field_simp
    ring
  simp only [e,sum_add_distrib,sum_sub_distrib,← mul_sum,←hu,←hv]
  rw [show (∑ i, F.ν i * a i * a i) = F.dot a a by rfl]
  ring

variable [DecidableEq I] [CharZero K]

theorem linkedScale (a : I → K) (u v w x : N → K) :
    F.linked ((F.vec a)ᵀ *ᵥ u) ((F.vec a)ᵀ *ᵥ v)
      ((F.vec a)ᵀ *ᵥ w) ((F.vec a)ᵀ *ᵥ x) = F.dot a a ^ 2 * F.linked u v w x := by
  have h (u v : N → K) (i : I) :
      read₂ (F.P i) ((F.vec a)ᵀ *ᵥ u) ((F.vec a)ᵀ *ᵥ v) =
      2*F.ν i*a i*read₂ (F.plane a) u v - F.dot a a*read₂ (F.P i) u v := by
    rw [evaluate₂,F.scaleP]
    simp only [read₂,Matrix.sub_mulVec,Matrix.smul_mulVec,dotProduct_sub,dotProduct_smul,smul_eq_mul]
  simp only [linked,h]
  exact F.reflectionSum a _ _ _ _ (F.readPlane a u v) (F.readPlane a w x)

theorem scaleOmega (a : I → K) : scales (F.vec a) (F.dot a a ^ 2) F.omega := by
  intro u v w x
  rw [readOmega,readOmega,F.linkedScale,F.linkedScale,F.linkedScale,mul_add,mul_sub]

omit [DecidableEq I] [CharZero K] in
theorem scaleOp {q : Tensor K N} (h : ∀ a, scales (F.vec a) (F.dot a a ^ 2) q)
    (w : Fin 4 → I → K) : scales (F.operator w) (F.multiplier w ^ 2) q := by
  rw [operator,multiplier,mul_pow,mul_pow,mul_pow]
  exact composeScale (composeScale (h _) (h _)) (composeScale (h _) (h _))

theorem scaleCombination (w : Fin 4 → I → K) (s t : K) :
    scales (F.operator w) (F.multiplier w ^ 2)
       (fun i j k l => s * F.omega i j k l + t * sq4 F.χ i j k l) := by
  apply F.scaleOp
  intro a
  exact linearScale _ _ (F.scaleOmega a) (quadraticScale (F.scaleChi a))

end System
end KSClifford
