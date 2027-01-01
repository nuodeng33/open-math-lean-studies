import JpOrbit

noncomputable section

open Finset Classical
namespace Jump

variable {I : Type} {s : Finset I} {w : I → Atom} {p M d : ℕ} {u y : G}

theorem orbit_div (v : Pivot s w p M) (ok : Legal d s w)
    (all : ∀ u ∈ K p, (row s w p M y u).Nonempty) : p ∣ d := by
  have h (u : G) (hu : u ∈ K p) : d • (y + M • u) = 0 := by
    obtain ⟨i,hi⟩ := all u hu
    have ht := (ok i (row_sub _ _ _ _ _ _ hi)).2.1
    have h' : code M (w i) = y + M • u := (mem_filter.mp hi).2
    rw [← h']
    unfold code
    rw [smul_comm,ht,smul_zero]
  have dy := h 0 (zeroK v.prime.pos)
  rw [smul_zero,add_zero] at dy
  by_contra nd
  have sub : K p ⊆ ({0} : Finset G) := by
    intro u hu
    have hd : d • u ∈ K p := by
      rw [memK v.prime.pos,smul_comm,(memK v.prime.pos).mp hu,smul_zero]
    have hz := h u hu
    rw [smul_add,dy,zero_add,smul_comm] at hz
    exact mem_singleton.mpr (injectK v.prime nd hu (injectK v.prime v.free hd hz))
  have c := card_le_card sub
  rw [cardK v.prime.pos,card_singleton] at c
  exact (Nat.not_lt_of_le c) v.prime.one_lt

theorem row_disjoint (v : Pivot s w p M) (y : G) :
    (↑(K p) : Set G).PairwiseDisjoint (row s w p M y) := by
  intro a ha b hb ne
  apply disjoint_left.mpr
  intro i hi hj
  have x : code M (w i) = y + M • a := (mem_filter.mp hi).2
  have z : code M (w i) = y + M • b := (mem_filter.mp hj).2
  have eq := add_left_cancel (x.symm.trans z)
  exact ne (sub_eq_zero.mp (injectK v.prime v.free (subK v.prime.pos ha hb)
    (by rw [smul_sub,eq,sub_self])))

theorem shift_legal (pp : p.Prime) (dv : p ∣ d) (ok : Legal d s w) (hu : u ∈ K p) :
    Legal d s (fun i => ((w i).shift u).flip) := by
  intro i hi
  obtain ⟨pos,ann,sgn⟩ := ok i hi
  have du := addOrderOf_dvd_iff_nsmul_eq_zero.mp
    ((addOrderOf_dvd_iff_nsmul_eq_zero.mpr ((memK pp.pos).mp hu)).trans dv)
  refine ⟨pos,?_,?_⟩
  · change d • ((w i).x + (w i).n • u) = 0
    rw [smul_add,ann,zero_add,smul_comm,du,smul_zero]
  · change -(w i).sign = 1 ∨ -(w i).sign = -1
    omega

end Jump
