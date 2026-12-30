import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Card

namespace FourWidth

open Finset
noncomputable section

variable {I C D : Type*} [LinearOrder I]

def Seen (S : Finset I) (col : I → C) (edge : I → I → D) (x : I) (d : D) : Prop :=
  ∃ a ∈ S, a < x ∧ col a = col x ∧ edge a x = d

def Twice (S : Finset I) (col : I → C) (edge : I → I → D) (x : I) (d : D) : Prop :=
  ∃ a ∈ S, a < x ∧ col a = col x ∧ edge a x = d ∧ Seen S col edge a d

open Classical in
def level (S : Finset I) (col : I → C) (edge : I → I → D) (x : I) (d : D) : Fin 3 :=
  if Twice S col edge x d then 2 else if Seen S col edge x d then 1 else 0

theorem seen_iff (S : Finset I) (col : I → C) (edge : I → I → D) (x : I) (d : D) :
    level S col edge x d ≠ 0 ↔ Seen S col edge x d := by
  classical
  by_cases hh : Twice S col edge x d
  · obtain ⟨a, ha, hlt, he, hd, _⟩ := id hh
    have hs : Seen S col edge x d := ⟨a, ha, hlt, he, hd⟩
    simp [level, hs, hh]
  by_cases hu : Seen S col edge x d <;> simp [level, hh, hu]

theorem twice_iff (S : Finset I) (col : I → C) (edge : I → I → D) (x : I) (d : D) :
    level S col edge x d = 2 ↔ Twice S col edge x d := by
  classical
  by_cases hh : Twice S col edge x d
  · simp [level, hh]
  by_cases hu : Seen S col edge x d <;> simp [level, hh, hu]

def Chain (S : Finset I) (col : I → C) (edge : I → I → D) : Prop :=
  ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, ∃ d ∈ S, a < b ∧ b < c ∧ c < d ∧
   col a = col b ∧ col b = col c ∧ col c = col d ∧
   edge a b = edge b c ∧ edge b c = edge c d

theorem same_tip (S : Finset I) (col : I → C) (edge : I → I → D)
    {x y : I} (hx : x ∈ S) (hy : y ∈ S) (hxy : x < y)
    (he : (col x, level S col edge x) = (col y, level S col edge y)) :
    Chain S col edge := by
  obtain ⟨hcol, hl⟩ := Prod.mk.inj he
  have h1 := (seen_iff S col edge y (edge x y)).mpr ⟨x, hx, hxy, hcol, rfl⟩
  rw [← hl] at h1
  have hs := (seen_iff S col edge x _).mp h1
  have h2 := (twice_iff S col edge y (edge x y)).mpr ⟨x, hx, hxy, hcol, rfl, hs⟩
  rw [← hl] at h2
  obtain ⟨b,hb,hbx,hc,hd,a,ha,hab,hca,hda⟩ := (twice_iff S col edge x _).mp h2
  exact ⟨a,ha,b,hb,x,hx,y,hy,hab,hbx,hxy,hca,hc,hcol,hda.trans hd.symm,hd⟩

theorem long_chain [Fintype C] [Fintype D] [DecidableEq D] (S : Finset I) (col : I → C) (edge : I → I → D)
    (hs : Fintype.card (C × (D → Fin 3)) < S.card) :
    Chain S col edge := by
  classical
  have hn : (univ : Finset (C × (D → Fin 3))).card < S.card := by
    simpa only [Finset.card_univ] using hs
  obtain ⟨x,hx,y,hy,hne,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hn
    (f := fun x => (col x, level S col edge x)) (fun _ _ => mem_univ _)
  rcases hne.lt_or_gt with h | h
  · exact same_tip S col edge hx hy h he
  exact same_tip S col edge hy hx h he.symm

end
end FourWidth
