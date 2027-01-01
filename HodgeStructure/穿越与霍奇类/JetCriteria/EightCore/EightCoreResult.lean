import EightCoreData0
import EightCoreData1
import EightCoreData2
import EightCoreData3
import EightCoreShort

namespace EightCore
set_option maxHeartbeats 1200000

theorem table : Tested 0 8192 :=
  merge (merge tested0 tested1) (merge tested2 tested3)

theorem large_test (i : Nat) (hi : i < 8192) :
    ∃ u, Nat.gcd u 420 = 1 ∧ 1596 ≤ total (unpack i) u ∧
      (1680 ≤ total (unpack i) u ∨ (i,u) ∈ small) := by
  obtain ⟨u,hh⟩ := table i (Nat.zero_le i) hi
  simp only [certificate, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    decide_eq_true_eq, List.contains_iff_mem] at hh
  exact ⟨u,hh.1.1,hh.1.2,hh.2⟩

theorem min_score (i : Nat) (hi : i < 8192) :
    ∃ u, Nat.gcd u 420 = 1 ∧ 1596 ≤ total (unpack i) u := by
  obtain ⟨u,a,b,_⟩ := large_test i hi
  exact ⟨u,a,b⟩

theorem residue_pos {x u : Nat} (hu : Nat.gcd u 420 = 1)
    (hx : 0 < x) (hx' : x < 420) : 0 < (x*u)%420 := by
  have cop : Nat.Coprime 420 u := Nat.Coprime.symm hu
  apply Nat.pos_of_ne_zero
  intro h0
  have := Nat.le_of_dvd hx (cop.dvd_of_dvd_mul_right (Nat.dvd_of_mod_eq_zero h0))
  omega

theorem no_pair (i x y : Nat) (hi : i < 8192)
    (hx : 0 < x) (hx' : x < 420) :
    ∃ u, Nat.gcd u 420 = 1 ∧
      total (unpack i) u + (x*u)%420 + (y*u)%420 ≠ 1680 := by
  obtain ⟨u,hu,_,ht⟩ := large_test i hi
  by_cases eq : total (unpack i) u + (x*u)%420 + (y*u)%420 = 1680
  · have h0 := residue_pos hu hx hx'
    have m : (i,u) ∈ small := ht.resolve_left (by omega)
    have ok : blocked i u = true := List.all_eq_true.mp short_pairs (i,u) m
    have ok' : blockedAt i u ((x*u)%420) = true :=
      List.all_eq_true.mp ok _ (List.mem_range.mpr (by omega))
    have e : 1680 - total (unpack i) u - (x*u)%420 = (y*u)%420 := by omega
    simp only [blockedAt, e, List.any_eq_true, Bool.and_eq_true, beq_iff_eq,
      bne_iff_ne, Nat.mod_mul_mod, Nat.mul_assoc] at ok'
    obtain ⟨v, _, hv, hn⟩ := ok'
    exact ⟨u*v,hv,hn⟩
  · exact ⟨u,hu,eq⟩

theorem gaps_comm (x y : Core) : gaps x y = gaps y x := by
  have h : ∀ a b, neq a b = neq b a := by
    intro a b
    by_cases e : a = b
    · rw [e]
    · simp [neq,e,Ne.symm e]
  unfold gaps
  rw [h x.a y.a,h x.b y.b,h x.c y.c,h x.d y.d,h x.e y.e]

theorem common_unit (i j : Nat) (hi : i < 8192) (hj : j < 8192)
    (hg : gaps (unpack i) (unpack j) ≤ 2) :
    ∃ u, Nat.gcd u 420 = 1 ∧
      2520 < total (unpack i) u + total (unpack j) u ∧
      (gaps (unpack i) (unpack j) ≤ 1 →
           2940 < total (unpack i) u + total (unpack j) u) := by
  obtain ⟨u,hu,_,tu⟩ := large_test i hi
  obtain ⟨v,hv,_,tv⟩ := large_test j hj
  rcases tu with lg | a
  · have h := total_change (unpack i) (unpack j) u
    exact ⟨u,hu,by omega,by omega⟩
  rcases tv with lg | b
  · have h := total_change (unpack j) (unpack i) v
    rw [gaps_comm] at h
    exact ⟨v,hv,by omega,by omega⟩
  have h : joint i j = true :=
    List.all_eq_true.mp (List.all_eq_true.mp short_joint (i,u) a) (j,v) b
  simp only [joint,Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true,
     Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨t,_,ht,lt⟩ := h.resolve_left (by omega)
  exact ⟨t,ht,by omega,fun _ => lt⟩

theorem no_opposite (i j : Nat) (hi : i < 8192) (hj : j < 8192)
    (hg : gaps (unpack i) (unpack j) ≤ 2) :
    ∃ u, Nat.gcd u 420 = 1 ∧
      2520 < total (unpack i) u + total (unpack j) u := by
  obtain ⟨u,h,h₁,_⟩ := common_unit i j hi hj hg
  exact ⟨u,h,h₁⟩

theorem no_double (i j : Nat) (hi : i < 8192) (hj : j < 8192)
    (hg : gaps (unpack i) (unpack j) ≤ 1) (x : Nat) :
    ∃ u, Nat.gcd u 420 = 1 ∧
      2940 < total (unpack i) u + total (unpack j) u + 2*((x*u)%420) := by
  obtain ⟨u,h,_,h₁⟩ := common_unit i j hi hj (by omega)
  exact ⟨u,h,by have := h₁ hg; omega⟩

end EightCore
