import FourWidth.Table
import Mathlib.Algebra.BigOperators.RingEquiv

namespace FourWidth
open Finset

variable {I R K D : Type*} [Fintype I] [CommRing R] [CommRing K] [CommRing D] [IsDomain D]
    (z : I → R) (rel : I → I → Prop) (π : R →+* D) (res : D →+* K)

def Strict : Prop :=
  (∀ i, π (z i) ≠ 0) ∧
   ∀ i j, rel i j → ∃ c : D, π (z j) = π (z i) * c ∧ res c = 0

variable {z rel π res}

theorem extreme (hp : Strict z rel π res) {t : I → R}
    (hz : Eval z t = 0) (i : I) (hi : ∀ j, j ≠ i → t j ≠ 0 → rel i j) :
    res (π (t i)) = 0 := by
  classical
  have hh (j : I) : ∃ c : D, π (t j * z j) = π (z i) * c ∧
      res c = if i = j then res (π (t i)) else 0 := by
    by_cases he : i = j
    · subst j
      exact ⟨π (t i), by rw [map_mul, mul_comm], by simp⟩
    by_cases ht : t j = 0
    · exact ⟨0, by simp [ht], by simp [he]⟩
    obtain ⟨c,hc,hc'⟩ := hp.2 i j (hi j (Ne.symm he) ht)
    exact ⟨π (t j)*c,by rw [map_mul,hc,mul_left_comm],by simp [hc',he]⟩
  choose c hc hd using hh
  have hzero : π (z i) * ∑ j, c j = 0 := by
    have h := congrArg π hz
    unfold Eval at h
    rw [map_sum,map_zero] at h
    simp only [hc,← Finset.mul_sum] at h
    exact h
  have he := (mul_eq_zero.mp hzero).resolve_left (hp.1 i)
  have he' := congrArg res he
  simpa only [map_sum, hd, Finset.sum_ite_eq, mem_univ, ite_true, map_zero] using he'

theorem commons {d : D} (hd : d ≠ 0) (hh : ∀ i, π (z i) = d)
    (res : D →+* K) {t : I → R} (hz : Eval z t = 0) : ∑ i, res (π (t i)) = 0 := by
  have h := congrArg π hz
  unfold Eval at h
  rw [map_sum,map_zero] at h
  simp only [map_mul,hh,← Finset.sum_mul] at h
  have hu := (mul_eq_zero.mp h).resolve_right hd
  simpa only [map_sum,map_zero] using congrArg res hu

variable [LinearOrder I]
variable {E : Type*} [CommRing E] [IsDomain E]
variable {π' : R →+* E} {res' : E →+* K}

theorem between (left : Strict z (· < ·) π res)
    (right : Strict z (· > ·) π' res') (same : ∀ x, res (π x) = res' (π' x))
    {t : I → R} (hz : Eval z t = 0) {S : Finset I} (hs : On S t)
    {i : I} (hi : res (π (t i)) ≠ 0) : i ∈ S ∧
       (∃ a ∈ S, a < i) ∧ (∃ b ∈ S, i < b) := by
  have hz' (j) (hj : t j ≠ 0) : j ∈ S := by
    by_contra h
    exact hj (hs _ h)
  refine ⟨hz' _ (fun h => hi (by rw [h,map_zero,map_zero])), ?_, ?_⟩
  · by_contra h
    apply hi
    apply extreme left hz
    intro j hj hne
    exact lt_of_not_ge (fun hlt => h ⟨j,hz' _ hne,lt_of_le_of_ne hlt hj⟩)
  by_contra h
  apply hi
  rw [same]
  apply extreme right hz
  intro j hj hne
  exact lt_of_not_ge (fun hlt => h ⟨j,hz' _ hne,lt_of_le_of_ne hlt hj.symm⟩)

omit [Fintype I] in
theorem triple_card {S : Finset I} {a b c : I} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hab : a < b) (hbc : b < c) : 3 ≤ S.card := by
  have e2 := card_erase_add_one hc
  have e3 := card_erase_add_one (mem_erase.mpr ⟨hbc.ne,hb⟩ : b ∈ S.erase c)
  have e4 : 0 < ((S.erase c).erase b).card :=
    Finset.card_pos.mpr ⟨a,mem_erase.mpr ⟨hab.ne,mem_erase.mpr ⟨(hab.trans hbc).ne,ha⟩⟩⟩
  omega

omit [Fintype I] in
theorem quad_card {S : Finset I} {a b c d : I}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (hab : a < b) (hbc : b < c) (hcd : c < d) : 4 ≤ S.card := by
  have e1 := card_erase_add_one hd
  have e2 := triple_card (S := S.erase d)
    (mem_erase.mpr ⟨((hab.trans hbc).trans hcd).ne,ha⟩)
    (mem_erase.mpr ⟨(hbc.trans hcd).ne,hb⟩)
    (mem_erase.mpr ⟨hcd.ne,hc⟩) hab hbc
  omega

end FourWidth
