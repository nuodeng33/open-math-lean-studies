module

public import RankCompetition.TR05.Weights
public import Mathlib.Algebra.BigOperators.Fin

/-!
Encoding the high-degree part of the differential at a coordinate collision.
The unknowns are the base variation and, at each ordinary site, its weight
and logarithmic coordinate variations.
-/

@[expose] public section
set_option autoImplicit false
open Finset
namespace RankCompetition.TR05.Radix

variable {h k : ℕ}

abbrev Positions (h k : ℕ) := Fin k → Fin h → ℕ

def start (h : ℕ) (i : Fin k) := h + (h+1)*i.val

def row (B : ℕ) (x : Positions h k) (s : List (Fin h)) : Word :=
  plus (if s.length = 2 then total (fun j => atom B j.val) s else zero)
    (total (fun i : Fin k =>
      scale (s.map (x i)).prod (plus (atom B (start h i))
        (total (fun j => atom B (start h i + (j.val + 1))) s))) (List.finRange k))

noncomputable def form (x : Positions h k) (s : Finset (Fin h))
    (y : Fin h → ℝ) (t : Fin k → ℝ) (v : Fin k → Fin h → ℝ) : ℝ :=
  (if s.card = 2 then ∑ j ∈ s, y j else 0) +
  ∑ i, (∏ j ∈ s, (x i j : ℝ)) * (t i + ∑ j ∈ s, v i j)

noncomputable def vector (y : Fin h → ℝ) (t : Fin k → ℝ)
    (v : Fin k → Fin h → ℝ) (l : ℕ) : ℝ :=
  if a : l < h then y ⟨l,a⟩ else
  if b : (l-h)/(h+1) < k then
    let i : Fin k := ⟨_,b⟩
    let w := (l-h)%(h+1)
    if c : w = 0 then t i else v i ⟨w-1,by
      have hw : w < h + 1 := Nat.mod_lt _ (by omega)
      omega⟩
  else 0

variable (y : Fin h → ℝ) (t : Fin k → ℝ) (v : Fin k → Fin h → ℝ)

theorem vec_first (j : Fin h) : vector y t v j.val = y j := by simp [vector,j.isLt]

theorem vec_base (i : Fin k) : vector y t v (start h i) = t i := by
  simp [vector,start,i.isLt]

theorem vec_move (i : Fin k) (j : Fin h) :
    vector y t v (start h i + (j.val+1)) = v i j := by
  let w := j.val+1
  have hw : w < h+1 := by omega
  have he : start h i + (j.val+1) - h = w + (h+1)*i.val := by unfold start; omega
  have hh : ¬ start h i + (j.val+1) < h := by unfold start;omega
  simp only [vector,dite_eq_right hh,he,Nat.add_mul_div_left _ _ (by omega : 0 < h+1),
    Nat.div_eq_of_lt hw,zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hw]
  simp [i.isLt,w]

theorem row_spells {B : ℕ} (x : Positions h k) {s : List (Fin h)} (hs : s.Nodup) :
    Spells B (vector y t v) (row B x s) (form x s.toFinset y t v) := by
  unfold row form
  apply Spells.add
  · rw [List.toFinset_card_of_nodup hs,List.sum_toFinset _ hs]
    split
    · exact spells_total s fun j _ => by simpa only [vec_first] using
        (Spells.one (B:=B) (z:=vector y t v) j.val)
    exact Spells.nil
  · rw [←List.toFinset_finRange k,List.sum_toFinset _ (List.nodup_finRange k)]
    refine spells_total _ (fun i _ => ?_)
    rw [List.sum_toFinset _ hs, ←Nat.cast_prod,List.prod_toFinset _ hs]
    apply Spells.mul
    apply Spells.add
    · simpa only [vec_base] using (Spells.one (B:=B) (z:=vector y t v) (start h i))
    exact spells_total s fun j _ => by simpa only [vec_move] using
      (Spells.one (B:=B) (z:=vector y t v) (start h i + (j.val+1)))

end RankCompetition.TR05.Radix
