import FourWidth.Branch
import FourWidth.Table
import Mathlib.Data.Fintype.BigOperators

namespace FourWidth

open Finset
variable {I C H B R : Type*} [LinearOrder I] [Fintype I] [LinearOrder H]
variable [Fintype C] [Fintype B] [DecidableEq B] [CommRing R]
variable {D : B → Type*} [∀ i, CommRing (D i)]
variable {π : ∀ i, R →+* D i} {z : I → R} {col : I → C} {v : B → I → H}

theorem long_drop (hp : Differences π z col v)
    (hj : ∀ x y, (∀ i, π i x = π i y) → x = y) (S : Finset I)
    (hbound : Fintype.card C * 3^(3^Fintype.card B) < S.card) : CanDrop z S := by
  have hs : Fintype.card (C × ((B → Fin 3) → Fin 3)) < S.card := by
    simpa only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] using hbound
  obtain ⟨a,ha,b,hb,c,hc,d,hd,hab,hbc,hcd,hcol,hcol',hcol'',ht,ht'⟩ :=
    long_chain S col (tip v) hs
  obtain ⟨x,y,he⟩ := difference hp hj hcol hcol' hcol'' ht ht'
  obtain ⟨t,hz,htb,hts,hgen⟩ := four hab hbc hcd he
  refine ⟨b,hb,t,hz,htb,?_,hgen⟩
  intro i hi
  apply hts
  simp only [mem_insert, mem_singleton]
  rintro (rfl | rfl | rfl | rfl)
  · exact hi ha
  · exact hi hb
  · exact hi hc
  · exact hi hd

theorem four_bound (hp : Differences π z col v)
    (hj : ∀ x y, (∀ i, π i x = π i y) → x = y) :
    ∃ T : Finset I, T.card ≤ Fintype.card C * 3^(3^Fintype.card B) ∧
        ∀ t, Eval z t = 0 → ∃ u, Eval z u = 0 ∧ On T u ∧ t-u ∈ Generated z 4 := by
  obtain ⟨T,_,hT,hrep⟩ := thinning _ (long_drop hp hj) univ
  exact ⟨T,hT,fun t ht => hrep t ht (fun i hi => (hi (mem_univ i)).elim)⟩

end FourWidth
