module

public import RankCompetition.NR01.ShadowDouble

/-!
# Counting arcs obstructed by invisible neighbors
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Cubic

open Gon

variable {n : ℕ}

open Slice

namespace Restricted

variable {r d : ℕ} [NeZero n] (F : Restricted n r d) {i j a b x y : Fin n} {s t : Fin r}


open Fin.CommRing

def coveredBy (X : Finset (Fin n)) (m : ℕ) :=
  X.biUnion (fun x => (range m).image (fun k : ℕ => x + (k:Fin n)))

theorem cover_size (X : Finset (Fin n)) (m : ℕ) :
    (coveredBy X m).card ≤ X.card * m := by
  have h (x : Fin n) (_ : x ∈ X) : ((range m).image (fun k : ℕ => x + (k:Fin n))).card ≤ m :=
    card_image_le.trans (card_range m).le
  have he := sum_le_sum h
  rw [sum_const,smul_eq_mul] at he
  exact card_biUnion_le.trans he

theorem within {e a : Fin n} {m : ℕ} {X : Finset (Fin n)}
    (hc : e ∉ coveredBy X m) (ha : a ∈ X) (k : ℕ)
    (hk : k < m) (he : a + (k:Fin n) = e) : False :=
  hc (mem_biUnion.mpr ⟨a,ha,mem_image.mpr ⟨k,mem_range.mpr hk,he⟩⟩)

theorem cast_gap (e a : Fin n) : ((e-a).val : Fin n) = e-a := by
  apply Fin.ext
  rw [Fin.val_natCast,Nat.mod_eq_of_lt (e-a).isLt]

theorem arc_cover (hn : 35 ≤ n) (hs : 2*(d+1) < n)
    (hk : 2*(r+1-d+1) < n) (hd : 2 ≤ d) (hk' : 2 ≤ r+1-d) (i : Fin n) :
    i+1+1 ∈ coveredBy F.X (max d (r+1-d+1)+1) ∪
      coveredBy F.Y (max (d+2) (r+1-d)+1) := by
  by_contra h
  obtain ⟨hx,hy⟩ := not_or.mp (mt mem_union.mpr h)
  apply F.pair_conflict hn hs hk hd hk' (i := i)
  · intro a _ hle
    constructor
    · intro he
      apply within hy he ((i-a).val+2) (by omega)
      rw [Nat.cast_add,cast_gap,Nat.cast_ofNat,show (2:Fin n) = 1+1 by ring]
      abel
    intro he
    apply within hx he (i-a).val (by omega)
    rw [cast_gap]
    abel
  · intro a hp hle
    constructor
    · intro he
      apply within hy he ((i+1-a).val+1) (by omega)
      rw [Nat.cast_succ,cast_gap]
      abel
    intro he
    apply within hx he ((i+1-a).val-1) (by omega)
    rw [Nat.cast_sub hp,cast_gap,Nat.cast_one]
    abel
  · intro a _ hle
    constructor
    · intro he
      obtain ⟨a',ha',he'⟩ := mem_image.mp he
      have ha : a+1 ∈ F.X := by rw [← he',sub_add_cancel]; exact ha'
      apply within hx ha ((i-a).val+1) (by omega)
      rw [Nat.cast_succ,cast_gap]
      abel
    intro he
    apply within hy he (i-a).val (by omega)
    rw [cast_gap]
    abel
  intro a hp hle
  constructor
  · intro he
    obtain ⟨a',ha',he'⟩ := mem_image.mp he
    have ha : a+1 ∈ F.X := by rw [← he',sub_add_cancel]; exact ha'
    apply within hx ha (i+1-a).val (by omega)
    rw [cast_gap]
    abel
  intro he
  apply within hy he ((i+1-a).val-1) (by omega)
  rw [Nat.cast_sub hp,cast_gap,Nat.cast_one]
  abel

theorem quantitative (hn : 35 ≤ n) (hs : 2*(d+1) < n)
    (hk : 2*(r+1-d+1) < n) (hd : 2 ≤ d) (hk' : 2 ≤ r+1-d) :
    n ≤ F.X.card * (max d (r+1-d+1)+1) + F.Y.card * (max (d+2) (r+1-d)+1) := by
  have hsub : (univ : Finset (Fin n)) ⊆ coveredBy F.X (max d (r+1-d+1)+1) ∪
      coveredBy F.Y (max (d+2) (r+1-d)+1) := by
    intro e _
    simpa using F.arc_cover hn hs hk hd hk' (e-1-1)
  have h := (card_le_card hsub).trans (card_union_le _ _)
  rw [card_univ,Fintype.card_fin] at h
  exact h.trans (Nat.add_le_add (cover_size _ _) (cover_size _ _))

end Restricted

end RankCompetition.NR01.Odd.Cubic
