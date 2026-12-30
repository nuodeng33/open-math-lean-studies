import IsoBox

namespace IsoInsert
open Finset
noncomputable section

variable {R : Type*} [CommRing R] {m d : ℕ}

def Examples (R : Type*) [CommRing R] (d : ℕ) (I : Type*) [Fintype I] [DecidableEq I] :=
  ∃ v w : I → Plane (Box R d) R,
    Dual (polar cross) v w ∧ (∀ i, quad squares (v i) = 0) ∧
    quad squares (∑ i, v i) = 0

theorem reindex {I : Type*} [Fintype I] [DecidableEq I]
    (h : Examples R d I) (hm : m = Fintype.card I) : Examples R d (Fin m) := by
  obtain ⟨v,w,h1,h2,h3⟩ := h
  let e : Fin m ≃ I := Fintype.equivOfCardEq (by simp [hm])
  refine ⟨fun i => v (e i),fun i => w (e i),?_,fun i => h2 (e i),?_⟩
  · intro i j
    simp only [h1 _ _,e.apply_eq_iff_eq]
  · rw [Equiv.sum_comp e v]
    exact h3

theorem two (R : Type*) [CommRing R] (hd : 1 ≤ d) : Examples R d Bool := by
  let a : Fin d := ⟨0,hd⟩
  let v : Bool → Plane (Box R d) R
    | false => (0,1,0)
    | true  => (unit R (true,a),0,0)
  let w : Bool → Plane (Box R d) R
    | false => (0,0,1)
    | true  => (unit R (false,a),0,0)
  have h : cross (unit R (true,a)) (unit R (false,a)) = 1 := by
    simpa using unit_pair R (true,a) (true,a)
  have hs : squares (0 : Box R d) = 0 := by simp [squares]
  refine ⟨v,w,?_,?_,?_⟩
  · intro i j
    cases i <;> cases j <;> simp [v,w,polar,h,cross_zero,zero_cross]
  · intro i
    cases i <;> simp [v,quad,unit_iso,hs]
  · rw [Fintype.sum_bool]
    simp [v,quad,unit_iso]

theorem all_lengths (R : Type*) [CommRing R] (hd : 1 ≤ d) (lo : 2 ≤ m)
    (hi : m ≤ 2*d+2) : Examples R d (Fin m) := by
  by_cases he : m = 2
  · exact reindex (two R hd) (by simp [he])
  have pos : 0 < m-2 := by omega
  have : Nonempty (Fin (m-2)) := ⟨⟨0,pos⟩⟩
  have len : Fintype.card (Fin (m-2)) ≤ 2*d := by rw [Fintype.card_fin];omega
  exact reindex (I := Bigger (Fin (m-2))) (many len)
    (by simp [Bigger];omega)

end
end IsoInsert
