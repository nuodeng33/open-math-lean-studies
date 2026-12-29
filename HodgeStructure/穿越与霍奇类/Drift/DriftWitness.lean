import DriftFail

noncomputable section
namespace MovingPole
open PowerSeries IsLocalRing Matrix
open scoped Polynomial
attribute [local instance] jetLocal jetComplete
variable {K : Type*} [Field K] {n k h : ℕ}

theorem quadIdentity {R : Type*} [CommRing R] (u t p q : R)
    (he : p^2 = u*p*q - t*q^2) : Relation 2 p q := by
  refine ⟨fun i => if i = 0 then -t else u,?_⟩
  rw [Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_zero,he]
  simp
  ring

theorem quadTerm {R : Type*} [CommRing R] (u t : R) (h : ℕ) (ht : t^(h+1) = 0) :
    Relation 2 (term u t (h+1)) (term u t h) := by
  have he := gap u t h
  rw [ht,neg_zero,sub_eq_zero,term] at he
  refine quadIdentity u t _ _ ?_
  rw [←he]
  ring

theorem escape (hkn : k ≤ n) (hl : n < k*(h+1)) (K : Type*) [Field K] :
    ∃ M : Matrix (Fin 2) (Fin 2) (J K n)⟦X⟧, ∃ v : Fin 2 → (J K n)⟦X⟧,
       Parallel M v 1 ∧ (v 1).map (residue (J K n)) ≠ 0 ∧ central (v 1) = h ∧
       Relation 2 ((M *ᵥ v) 1) (v 1) ∧ ¬(v 1).map (cut K hkn) ∣
            ((M *ᵥ v) 1).map (cut K hkn) := by
  have hk : 0 < k := Nat.pos_of_ne_zero (by intro e;rw [e,zero_mul] at hl;omega)
  have hh : 0 < h := Nat.pos_of_ne_zero (by intro e;rw [e,zero_add,mul_one] at hl;omega)
  let t := C (parameter K n k)
  have ht : t^(h+1) = 0 := by
    rw [show t = C (parameter K n k) from rfl,
      ←map_pow,(parameterPower K n k (h+1)).mpr hl,map_zero]
  refine ⟨mat X t,pair X t h,matchesAt _ _ _ ht,basePower K n hk h,atHeight K n hk h,?_⟩
  rw [step]
  change Relation 2 (term X t (h+1)) (term X t h) ∧
    ¬ (term X t h).map (cut K hkn) ∣ (term X t (h+1)).map (cut K hkn)
  refine ⟨quadTerm _ _ _ ht,?_⟩
  dsimp only [t]
  rw [mapped,mapped,map_X,map_C,restricted hkn]
  obtain ⟨a,ha⟩ := Nat.exists_eq_succ_of_ne_zero (show h ≠ 0 by omega)
  rw [ha]
  exact fails K hk a

end MovingPole
