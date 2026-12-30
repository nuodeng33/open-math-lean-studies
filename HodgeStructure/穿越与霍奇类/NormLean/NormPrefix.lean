import NormCube
import Mathlib.Order.PiLex

namespace NormTensor

open Finset
noncomputable section

variable {k n : ℕ} {R : Type*} [CommRing R]

def pairSet (x : Word k n) (i j : Fin n) := occ x i ∪ occ x j

def paint (x : Word k n) (i j : Fin n) (U : Finset (Fin k)) : Word k n :=
  fun p => if p ∈ U then j else if x p = j then i else x p

@[simp] theorem mem_pair {x : Word k n} {i j : Fin n} {p : Fin k} :
    p ∈ pairSet x i j ↔ x p = i ∨ x p = j := by
  simp [pairSet]

theorem paint_orig (x : Word k n) (i j : Fin n) : paint x i j (occ x j) = x := by
  funext p
  by_cases h : x p = j <;> simp [paint,h]

theorem paint_insert (x : Word k n) (i j : Fin n) (U : Finset (Fin k)) (p : Fin k) :
    paint x i j (insert p U) = Function.update (paint x i j U) p j := by
  funext q
  by_cases h : q = p <;> simp [paint,h, Function.update_of_ne]

theorem paint_occ_i (x : Word k n) {i j : Fin n} (hne : i ≠ j) (U : Finset (Fin k)) :
    occ (paint x i j U) i = pairSet x i j \ U := by
  ext p
  by_cases a : p ∈ U <;> by_cases b : x p = j <;>
    simp [paint, a, b, Ne.symm hne]

theorem paint_occ_j (x : Word k n) {i j : Fin n} (hne : i ≠ j) (U : Finset (Fin k)) :
    occ (paint x i j U) j = U := by
  ext p
  by_cases a : p ∈ U <;> by_cases b : x p = j <;>
    simp [paint, a, b, hne]

theorem paint_lower (x : Word k n) {i j : Fin n} {c : Coeff k n R}
    (hne : i ≠ j) (e : Killed c i j) :
    Lower (fun U => c (paint x i j U)) (pairSet x i j) := by
  intro U _
  have h := e (paint x i j U)
  rw [move_eval, paint_occ_i x hne] at h
  simpa only [paint_insert] using h

def initial (x : Word k n) (p : Fin k) (i : Fin n) :=
  (occ x i).filter fun q => q ≤ p

@[simp] theorem mem_initial {x : Word k n} {p q : Fin k} {i : Fin n} :
    q ∈ initial x p i ↔ x q = i ∧ q ≤ p := by simp [initial]

def Lowest (c : Coeff k n R) (x : Word k n) : Prop :=
  c x ≠ 0 ∧ ∀ y, toLex y < toLex x → c y = 0

def Lattice (x : Word k n) : Prop :=
  ∀ p i, i < x p → (initial x p (x p)).card ≤ (initial x p i).card

theorem earlier {x : Word k n} {i j : Fin n} {p : Fin k} {U : Finset (Fin k)}
    (hlt : i < j) (sub : U ⊆ pairSet x i j)
    (ha : occ x j \ initial x p j ⊆ U) (hb : Disjoint (initial x p i) U)
    (hu : (occ x j \ U).Nonempty) : toLex (paint x i j U) < toLex x := by
  let q := (occ x j \ U).min' hu
  have hq := min'_mem (occ x j \ U) hu
  have jq : x q = j := mem_occ.mp (mem_sdiff.mp hq).1
  have nq : q ∉ U := (mem_sdiff.mp hq).2
  have le : q ≤ p := by
    by_contra h
    exact nq (ha (mem_sdiff.mpr ⟨mem_occ.mpr jq, fun h' => h (mem_initial.mp h').2⟩))
  change ∃ w, (∀ z, z < w → paint x i j U z = x z) ∧ paint x i j U w < x w
  refine ⟨q,?_, by simpa [paint,nq,jq] using hlt⟩
  intro z hz
  by_cases h : x z = j
  · have h' : z ∈ U := by
      by_contra no
      exact (not_le.mpr hz) (min'_le _ _ (mem_sdiff.mpr ⟨mem_occ.mpr h,no⟩))
    simp [paint,h,h']
  · have h' : z ∉ U := by
      intro yes
      have hi := (mem_pair.mp (sub yes)).resolve_right h
      exact disjoint_left.mp hb (mem_initial.mpr ⟨hi,(hz.le.trans le)⟩) yes
    simp [paint,h,h']

variable [IsDomain R] [CharZero R]

theorem paint_layer (x : Word k n) {i j : Fin n} {c : Coeff k n R}
    (hne : i ≠ j) (e : KilledAll c) (hx : c x ≠ 0) :
    Layer (fun U => c (paint x i j U)) (pairSet x i j) (occ x j).card := by
  intro U sub hu
  have h := balanced e hu i j
  rw [paint_occ_i x hne,paint_occ_j x hne,card_sdiff_of_subset sub] at h
  have ho := balanced e hx i j
  have hd : Disjoint (occ x i) (occ x j) :=
    disjoint_left.mpr fun _ hi hj => hne ((mem_occ.mp hi).symm.trans (mem_occ.mp hj))
  have size := card_union_of_disjoint hd
  change (pairSet x i j).card = _ at size
  have bound := card_le_card sub
  omega

theorem lattice_lead {c : Coeff k n R} {x : Word k n}
    (e : KilledAll c) (hx : Lowest c x) : Lattice x := by
  intro p i hlt
  let j := x p
  have hn : i ≠ j := hlt.ne
  by_contra hbad
  let A := occ x j \ initial x p j
  let B := initial x p i
  let V := pairSet x i j
  let J := occ x j
  let g := fun U => c (paint x i j U)
  have hsize : A.card + B.card < J.card := by
    have hs : initial x p j ⊆ J := filter_subset _ _
    have hgt : B.card < (initial x p j).card := lt_of_not_ge hbad
    have bound := card_le_card hs
    change (J \ initial x p j).card + _ < _
    rw [card_sdiff_of_subset hs]
    omega
  have js : J ⊆ V := subset_union_right
  have aj : A ⊆ J := sdiff_subset
  have hj : J ∈ between V A := mem_between.mpr ⟨js,aj⟩
  have bj : Disjoint B J :=
    disjoint_left.mpr fun _ hi hj' =>
      hn ((mem_initial.mp hi).1.symm.trans (mem_occ.mp hj'))
  have hg : Layer g V J.card := paint_layer _ hn e hx.1
  have hz : restricted g V A B = 0 := restrict_zero hg (paint_lower _ hn (e i j hn)) hsize
  unfold restricted at hz
  rw [sum_eq_single J] at hz
  · rw [ite_eq_left bj] at hz
    exact hx.1 (by simpa only [g, J, paint_orig] using hz)
  · intro U hu ne
    obtain ⟨sub,ha⟩ := mem_between.mp hu
    by_cases hb : Disjoint B U
    · rw [ite_eq_left hb]
      by_contra h0
      have lower : (J \ U).Nonempty := by
        by_contra hempty
        have hle : J ⊆ U := by
          intro z hz
          by_contra hn'
          exact hempty ⟨z,mem_sdiff.mpr ⟨hz,hn'⟩⟩
        exact ne (eq_of_subset_of_card_le hle (hg U sub h0).le).symm
      exact h0 (hx.2 _ (earlier hlt sub ha hb lower))
    · exact ite_eq_right hb
  · exact fun h => (h hj).elim

end
end NormTensor
