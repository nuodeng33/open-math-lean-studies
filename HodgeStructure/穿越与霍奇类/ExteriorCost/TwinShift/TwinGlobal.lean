import TwinRoots
namespace TwinShift
open Polynomial
variable {R : Type*} [CommRing R] [IsDomain R] {z : R} {m k l : ℕ}

theorem existence (hz : z^m=1) (hp : ∀ i, 0<i → i<m → z^i≠1)
    (hm : 4≤m) (hk : 2≤k) (hl : k≤l) (ha : k+l=m+1) :
    ∃ P Q : Matrix (Fin 2) (Fin 2) R[X], Pair m k l P Q := by
  have e := full_cycle hz hp (by omega)
  by_cases h : k=l
  · subst l
    have v : edge z 0 * edge z 1 * segment z 2 (m-2) = 1-X^m := by
      have f : segment z 0 2=edge z 0 * edge z 1 := by rw [seg_succ];simp [segment]
      rw [←f, ← e, ←show (0+2:ℕ) = 2 by rfl, seg_cat z 0 2 (m-2),
          show 2+(m-2)=m by omega]
    refine ⟨_,_,midpoint (by omega) (by omega) v (seg_zero ..) (edge_zero ..)
      (edge_zero ..) ((seg_deg ..).trans (by omega)) (edge_deg ..) (edge_deg ..) ?_⟩
    rw [edge_first,edge_first,pow_zero]
    intro contra
    exact hp 1 (by omega) (by omega) (neg_inj.mp contra).symm
  · have v : segment z (2*k-1) (m-(2*k-1)) * segment z 0 (2*k-1) = 1-X^m := by
      have u := seg_cat z 0 (2*k-1) (m-(2*k-1))
      rw [Nat.zero_add, show 2*k-1+(m-(2*k-1))=m by omega,e] at u
      rw [mul_comm,u]
    refine ⟨_,_,off_center hk (by omega) ha v (seg_zero ..) (seg_zero ..)
      (seg_deg ..) (seg_deg ..) (seg_nonzero (hp _ (by omega) (by omega)))⟩

end TwinShift
