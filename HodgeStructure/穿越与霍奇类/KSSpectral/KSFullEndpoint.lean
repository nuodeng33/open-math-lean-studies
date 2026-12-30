import KSFullBridge
import KSFullPeriodV

namespace KSFull
noncomputable section
open Finset KSClifford
open scoped Matrix

variable (L : Type*) [Field L] [CharZero L] {d : ℚ}

def intertwines (d : ℚ) (x y : Fin 8 → L) (t : QMat) :=
  periodV L d x y * base L t = base L t * periodV L d x y

theorem centralVec (hd : d ≠ 0) (u : Fin 8 → L) (t : (family hd).Z) :
    (fibre L).vec (includeV L d u) * base L t.val =
      base L t.val * (fibre L).vec (includeV L d u) := by
  rw [expandV,sum_mul,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [smul_mul_assoc,mul_smul_comm,←map_mul,←map_mul]
  have e : eV d i * t.val = t.val * eV d i :=
    ((family hd).τ_fixed i t.val).mp (((family hd).mem_Z t.val).mp t.property i)
  rw [e]

theorem centralPeriod (hd : d ≠ 0) (t : (family hd).Z) (x y : Fin 8 → L) :
    intertwines L d x y t.val := by
  rw [intertwines,periodV,KSClifford.System.rotation,Matrix.mul_assoc,
      centralVec L hd y t,←Matrix.mul_assoc,centralVec L hd x t,Matrix.mul_assoc]

theorem normalPeriod (d : ℚ) (x y : Fin 8 → L) :
    intertwines L d x y (pos d) := by
  have a := (fibre L).swap (perpNormal L d x)
  have b := (fibre L).swap (perpNormal L d y)
  rw [intertwines,periodV,KSClifford.System.rotation,←normalMatrix,
      ←Matrix.mul_assoc ((fibre L).vec (normal L d)),a,neg_mul,
      Matrix.mul_assoc ((fibre L).vec (includeV L d x)) ((fibre L).vec (normal L d)),
      b,mul_neg,neg_neg,Matrix.mul_assoc]

/-- The same rational test operators work for every frame. This
concerns the concrete matrices and their types, not cycle classes. -/
theorem spectralCoordinates (hd : d ≠ 0) :
    (∀ A, omitPos d A = ∑ i, (pairing ((family hd).E i) A / (family hd).ν i) • (family hd).E i) ∧
    (∃ (b : Module.Basis (Fin 4) ℚ (family hd).Z) (w : Fin 4 → (family hd).Z),
      (∀ x : QMat, (∑ s : Finset (Fin 8), ∑ j : Fin 4,
        ((((-1 : ℚ)^(s.card*(s.card-1)/2) * ∏ i ∈ s, (family hd).ν i)⁻¹) *
          Matrix.trace (((family hd).word s).val * (x * (w j).val))) •
          (((family hd).word s).val * (b j).val)) = x) ∧
      ∀ x y, intertwines L d x y (pos d) ∧
        (∀ j, intertwines L d x y (b j).val ∧ intertwines L d x y (w j).val)) := by
  obtain ⟨e,b,w,r⟩ := fullCoordinates hd
  exact ⟨e,b,w,r,fun x y => ⟨normalPeriod L d x y,fun j =>
    ⟨centralPeriod L hd (b j) x y,centralPeriod L hd (w j) x y⟩⟩⟩

theorem periodPacket (hd : d ≠ 0) (x y : Fin 8 → L)
    (hx : vDot L d x x = 1) (hy : vDot L d y y = 1) (h : vDot L d x y = 0) :
    (periodV L d x y * periodV L d x y = -1 ∧
    Pure₂ (periodV L d x y) (base L actual.χ) ∧
    Pure₂ (periodV L d x y) (base L (pos d * actual.χ)) ∧
    Pure₄ (periodV L d x y) (fibre L).omega ∧
    Pure₄ (periodV L d x y) (zL L)) ∧
    (∀ A, omitPos d (omitPos d A) = omitPos d A) ∧
    (∀ A, A ∈ LinearMap.range (omitPos d) ↔
       ∃ v : Fin 8 → ℚ, A = ∑ i, v i • (family hd).E i) ∧
    Module.finrank ℚ (family hd).Z = 4 ∧
    (∀ t : (family hd).Z, intertwines L d x y t.val) := by
  exact ⟨allFrames L d x y hx hy h, (splitFull hd).1,(splitFull hd).2.1,
    (splitFull hd).2.2.1,fun t => centralPeriod L hd t x y⟩

end
end KSFull
