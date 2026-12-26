module

public import RankCompetition.TR05.RadixTest

/-!
Compact integer rows for several mixed blocks. Each block contributes
one constant column, h ordinary columns and h polar columns. The final
verification acts on real weights throughout.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.TR05.Radix.Doubles

variable {h k : ℕ}

def slot (h : ℕ) (i : Fin k) := (2*h+1)*i.val

def item (B : ℕ) (x u : Positions h k) (s : List (Fin h)) : Word :=
  total (fun i : Fin k =>
    scale (s.map (x i)).prod
      (plus (plus (atom B (slot h i))
        (total (fun j => atom B (slot h i+(j.val+1))) s))
        (scale (s.map (u i)).sum (total (fun j => atom B (slot h i+(h+j.val+1))) s))))
    (List.finRange k)

variable (a : Fin k → ℝ) (v w : Fin k → Fin h → ℝ)

noncomputable def read (j : ℕ) : ℝ :=
  if he : j/(2*h+1) < k then
    let i : Fin k := ⟨_,he⟩
    let t := j%(2*h+1)
    if ha : t = 0 then a i else if ht : t ≤ h then v i ⟨t-1,by omega⟩
    else w i ⟨t-(h+1),by have : t < 2*h+1 := Nat.mod_lt _ (by omega);omega⟩
  else 0

noncomputable def expression (x u : Positions h k) (s : Finset (Fin h)) :=
  ∑ i, (∏ j ∈ s, (x i j : ℝ)) *
    (a i + ∑ j ∈ s, v i j + (∑ j ∈ s, (u i j : ℝ))*(∑ j ∈ s, w i j))

theorem center (i : Fin k) : read a v w (slot h i) = a i := by
  simp [read,slot,i.isLt]

theorem ordinary (i : Fin k) (j : Fin h) :
    read a v w (slot h i + (j.val+1)) = v i j := by
  have he : j.val + 1 < 2*h+1 := by omega
  rw [slot,add_comm]
  simp [read,Nat.add_mul_div_left _ _ (by omega : 0 < 2*h+1),Nat.div_eq_of_lt he,i.isLt,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt he,j.isLt]

theorem polar (i : Fin k) (j : Fin h) :
    read a v w (slot h i + (h+j.val+1)) = w i j := by
  have he : h + j.val + 1 < 2*h+1 := by omega
  rw [slot,add_comm]
  simp [read,Nat.add_mul_div_left _ _ (by omega : 0 < 2*h+1),Nat.div_eq_of_lt he,i.isLt,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt he,show ¬ h+j.val+1 ≤ h by omega,
    show h+j.val+1-(h+1) = j.val by omega]

theorem spells (B : ℕ) (x u : Positions h k) {s : List (Fin h)} (hs : s.Nodup) :
    Spells B (read a v w) (item B x u s) (expression a v w x u s.toFinset) := by
  unfold item expression
  rw [←List.toFinset_finRange k,List.sum_toFinset _ (List.nodup_finRange k)]
  refine spells_total _ (fun i _ => ?_)
  have he : (∑ j ∈ s.toFinset, (u i j : ℝ)) = ((s.map (u i)).sum : ℝ) := by
    rw [← Nat.cast_sum,List.sum_toFinset _ hs]
  rw [he,List.sum_toFinset _ hs,List.sum_toFinset _ hs,
    ← Nat.cast_prod,List.prod_toFinset _ hs]
  apply Spells.mul
  refine Spells.add (Spells.add ?_ ?_) ?_
  · simpa only [center] using Spells.one (B:=B) (z:=read a v w) (slot h i)
  · exact spells_total s fun j _ => by simpa only [ordinary] using
      (Spells.one (B:=B) (z:=read a v w) (slot h i+(j.val+1)))
  apply Spells.mul
  exact spells_total s fun j _ => by simpa only [polar] using
    (Spells.one (B:=B) (z:=read a v w) (slot h i+(h+j.val+1)))

end RankCompetition.TR05.Radix.Doubles
