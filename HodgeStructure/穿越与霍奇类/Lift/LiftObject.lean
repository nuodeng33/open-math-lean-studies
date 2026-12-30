import LiftAssembly

namespace SharedLift
open Finset
noncomputable section
variable {S H V : Type*} [AddCommMonoid V]

variable [Module ℝ V] {C : Assembly S H V}

theorem supplyQ {x : V} (hx : Supply C x) {q : ℚ} (hq : 0 ≤ q) :
    Supply C ((q:ℝ) • x) := by
  obtain ⟨m,hp,hm⟩ := hx
  have he : ((q.den:ℝ) * (q:ℝ)) = (q.num.natAbs:ℝ) := by
    have h := congrArg (Rat.cast (K:=ℝ)) (Rat.mul_den_eq_num q)
    rw [Rat.cast_mul,Rat.cast_natCast,Rat.cast_intCast] at h
    rw [mul_comm,h,Nat.cast_natAbs,abs_of_nonneg (Rat.num_nonneg.mpr hq)]
  refine ⟨m*q.den,Nat.mul_pos hp q.den_pos,?_⟩
  have h (r : ℕ) (u : V) : r • u = (r:ℝ) • u := (Nat.cast_smul_eq_nsmul ℝ r u).symm
  have ht := freeN hm q.num.natAbs
  rw [h, h m x,← mul_smul] at ht
  rw [h,Nat.cast_mul,← mul_smul,mul_assoc,he,mul_comm]
  exact ht

theorem supplyScale {x : V} {q : ℚ} (hq : 0 < q) (hx : FreeAt C ((q:ℝ) • x)) :
    Supply C x := by
  have hs : Supply C ((q:ℝ) • x) := ⟨1,one_pos,by simpa only [one_smul]⟩
  have hw := supplyQ hs (inv_pos.mpr hq).le
  rwa [Rat.cast_inv, inv_smul_smul₀ (show (q:ℝ) ≠ 0 by exact_mod_cast hq.ne')] at hw

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem assemble {s : Set E} {x : E} (o : V) (F : E →ₗ[ℝ] V)
    (hs : ∀ y ∈ s, Supply C (o + F y)) (hx : Mix s x) :
    Supply C (o + F x) := by
  obtain ⟨t,ht,q,hq,h1,he⟩ := hx
  have hu := supplySum (C:=C) t (fun y => (q y:ℝ) • (o + F y))
    (fun y hy => supplyQ (hs y (ht hy)) (hq y hy))
  have hu' : (∑ y ∈ t, (q y:ℝ)) = 1 := by rw [← Rat.cast_sum, h1,Rat.cast_one]
  simp only [smul_add,Finset.sum_add_distrib, ← Finset.sum_smul,hu',one_smul,
    ← map_smul,← map_sum,he] at hu
  exact hu

theorem oneObject {s : Set E} {x : E} {J : Type*}
    (o : V) (F : E →ₗ[ℝ] V) (L : J → E →ₗ[ℝ] ℝ)
    (sep : ∀ x y, (∀ j, L j x = L j y) → x = y)
    (hf : s.Finite) (hr : ∀ y ∈ s, RationalAt L y)
    (hy : ∀ y ∈ s, ∃ q : ℚ, 0 < q ∧ FreeAt C ((q:ℝ) • (o + F y)))
    (hz : RationalAt L x) (hx : x ∈ convexHull ℝ s) :
    ∃ m : ℕ, 0 < m ∧ ∀ R : Finset H,
      ∃ p, C.valid p ∧ Disjoint (C.mark p) R ∧ C.read p = m • (o + F x) := by
  apply assemble o F _ (exactWeights hf L sep hr hz hx)
  intro y h
  obtain ⟨q,hq,hf⟩ := hy y h
  exact supplyScale hq hf

end
end SharedLift
