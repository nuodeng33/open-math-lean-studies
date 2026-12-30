import KSFullTyped
import Mathlib.Tactic.FieldSimp

namespace KSClifford
open Finset
open scoped Matrix

variable {K N I : Type*} [Field K] [Fintype N]

def Pure₂ (g A : Mat K N) : Prop := ∀ (u v : N → K) (a b : K),
  gᵀ *ᵥ u = a • u → gᵀ *ᵥ v = b • v → a+b ≠ 0 → read₂ A u v = 0

def Pure₄ (g : Mat K N) (q : Tensor K N) : Prop := ∀ (u v w x : N → K) (a b c d : K),
  gᵀ *ᵥ u = a • u → gᵀ *ᵥ v = b • v → gᵀ *ᵥ w = c • w → gᵀ *ᵥ x = d • x →
  a+b+c+d ≠ 0 → read₄ q u v w x = 0

theorem pureLinear (g : Mat K N) {q r : Tensor K N} (hq : Pure₄ g q) (hr : Pure₄ g r)
    (t s : K) : Pure₄ g (fun i j k l => t * q i j k l + s * r i j k l) := by
  intro u v w x a b c d hu hv hw hx h
  rw [read₄_linear,hq _ _ _ _ _ _ _ _ hu hv hw hx h,hr _ _ _ _ _ _ _ _ hu hv hw hx h]
  ring

theorem pairZero {g A : Mat K N} (ha : Pure₂ g A)
    (u v w x : N → K) (a b c d : K)
    (hu : gᵀ *ᵥ u = a • u) (hv : gᵀ *ᵥ v = b • v)
    (hw : gᵀ *ᵥ w = c • w) (hx : gᵀ *ᵥ x = d • x)
    (h : a+b+c+d ≠ 0) : read₂ A u v * read₂ A w x = 0 := by
  by_cases e : a+b = 0
  · have e' : c+d ≠ 0 := by rw [e,zero_add] at h; exact h
    rw [ha _ _ _ _ hw hx e',mul_zero]
  · rw [ha _ _ _ _ hu hv e,zero_mul]

theorem pureSquare {g A : Mat K N} (ha : Pure₂ g A) : Pure₄ g (sq4 A) := by
  intro u v w x a b c d hu hv hw hx h
  rw [read₄_square,pairZero ha _ _ _ _ _ _ _ _ hu hv hw hx h,
      pairZero ha _ _ _ _ _ _ _ _ hu hw hv hx (by convert h using 1; ring),
      pairZero ha _ _ _ _ _ _ _ _ hu hx hv hw (by convert h using 1; ring)]
  ring

namespace System

variable [DecidableEq N] [Fintype I] (F : System K I N)

theorem readPlane (X : I → K) (u v : N → K) :
    read₂ (F.plane X) u v = ∑ i, X i * read₂ (F.P i) u v := by
  simp only [plane_apply,read₂,Matrix.sum_mulVec,Matrix.smul_mulVec,
     dotProduct_sum,dotProduct_smul,smul_eq_mul]

def linked (u v w x : N → K) :=
   ∑ i, (F.ν i)⁻¹ * (read₂ (F.P i) u v * read₂ (F.P i) w x)

theorem readOmega (u v w x : N → K) :
    read₄ F.omega u v w x = F.linked u v w x - F.linked u w v x + F.linked u x v w := by
  have h := read₄_sum (fun i => sq4 (F.P i)) (fun i => (F.ν i)⁻¹) u v w x
  rw [show F.omega = (fun i j k l => ∑ t, (F.ν t)⁻¹ * sq4 (F.P t) i j k l) by rfl,h]
  simp only [read₄_square,linked,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib]

variable [DecidableEq I]

theorem pureChi {X Y : I → K} (h : F.dot X Y = 0) : Pure₂ (F.rotation X Y) F.χ :=
  fun _ _ _ _ hu hv => read₂_invariant (F.dChi h) hu hv

theorem purePlane {X Y : I → K} (h : F.dot X Y = 0) (a : I → K)
    (hx : F.dot X a = 0) (hy : F.dot Y a = 0) :
    Pure₂ (F.rotation X Y) (F.plane a) :=
  fun _ _ _ _ hu hv => read₂_invariant (F.dPerpendicular h a hx hy) hu hv

theorem weightedPair {X Y : I → K} (h : F.dot X Y = 0)
    (u v : N → K) (a b : K) (hu : (F.rotation X Y)ᵀ *ᵥ u = a • u)
    (hv : (F.rotation X Y)ᵀ *ᵥ v = b • v) (i : I) :
    (a+b)*read₂ (F.P i) u v =
     (2*F.ν i*Y i) * read₂ (F.plane X) u v - (2*F.ν i*X i) * read₂ (F.plane Y) u v := by
  rw [←read₂_weight hu hv, F.dLetter h]
  simp only [read₂,Matrix.sub_mulVec,Matrix.smul_mulVec,dotProduct_sub,dotProduct_smul,smul_eq_mul]

theorem weightedLink {X Y : I → K} (h : F.dot X Y = 0)
    (u v w x : N → K) (a b c d : K)
    (hu : (F.rotation X Y)ᵀ *ᵥ u = a • u) (hv : (F.rotation X Y)ᵀ *ᵥ v = b • v)
    (hw : (F.rotation X Y)ᵀ *ᵥ w = c • w) (hx : (F.rotation X Y)ᵀ *ᵥ x = d • x) :
    (a+b+c+d)*F.linked u v w x = 0 := by
  have h1 (i : I) : (a+b+c+d) * ((F.ν i)⁻¹ * (read₂ (F.P i) u v * read₂ (F.P i) w x)) =
     2*read₂ (F.plane X) u v * (Y i * read₂ (F.P i) w x) -
     2*read₂ (F.plane Y) u v * (X i * read₂ (F.P i) w x) +
     2*read₂ (F.plane X) w x * (Y i * read₂ (F.P i) u v) -
     2*read₂ (F.plane Y) w x * (X i * read₂ (F.P i) u v) := by
    have h2 := F.weightedPair h _ _ _ _ hu hv i
    have h3 := F.weightedPair h _ _ _ _ hw hx i
    have nz := F.nz i
    field_simp
    linear_combination read₂ (F.P i) w x * h2 + read₂ (F.P i) u v * h3
  rw [linked,mul_sum]
  simp only [h1,sum_add_distrib,sum_sub_distrib,←mul_sum,←F.readPlane]
  ring

theorem pureOmega {X Y : I → K} (h : F.dot X Y = 0) :
    Pure₄ (F.rotation X Y) F.omega := by
  intro u v w x a b c d hu hv hw hx hs
  have h₁ := F.weightedLink h _ _ _ _ _ _ _ _ hu hv hw hx
  have h₂ := F.weightedLink h _ _ _ _ _ _ _ _ hu hw hv hx
  have h₃ := F.weightedLink h _ _ _ _ _ _ _ _ hu hx hv hw
  rw [show a+c+b+d = a+b+c+d by ring] at h₂
  rw [show a+d+b+c = a+b+c+d by ring] at h₃
  rw [F.readOmega,(mul_eq_zero.mp h₁).resolve_left hs,(mul_eq_zero.mp h₂).resolve_left hs,
      (mul_eq_zero.mp h₃).resolve_left hs,sub_self,add_zero]

end System
end KSClifford
