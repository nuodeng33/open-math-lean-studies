module

public import RankCompetition.TR05.JetEdgeTree
public import RankCompetition.TR05.JetTriangleLiftWalk

/-!
Reorder the actual extra factors and stop a branch once the product bound persists.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
namespace RankCompetition.TR05.Jet.Edge

open Module RankCompetition.TR05.Group RankCompetition.TR05.Group.Block
open Replicate Plane
variable {d t k r : ℕ} {n : Fin d → ℕ} {S T : Finset (Fin d)} {p : Full n} {i : Fin d}
variable {a b c j w u z M P : ℕ}
open Twin.Test (Axes height prod upper)
open Triangle.Lift (width mass cap)
variable {l : List ℕ}

theorem grow_tall (h : tall a b l=true) (ha : 2≤a) (hb : a≤b) (hz : 2≤z) (hl : z≤a) :
    tall a b (z::l)=true := by
  let w := a+b-2+height l
  have hw : 3 ≤ w := by
    by_contra! hu
    have hh : a=2 ∧ b=2 ∧ height l=0 := by unfold w at hu;omega
    have bound : ∀ k, height k=0 → prod k ≤ 1 := by
      intro k
      induction k with
      | nil => simp [prod]
      | cons i k ih =>
        intro hg
        rw [height] at hg
        rw [prod]
        exact Nat.mul_le_mul (by omega : i≤1) (ih (by omega))
    have := bound l hh.2.2
    simp only [tall,decide_eq_true_eq,hh.1,hh.2.1,hh.2.2] at h
    omega
  have hs := Replicate.grow hw (by unfold w;omega : z≤w) (by omega : 1≤z)
  rw [tall,decide_eq_true_eq] at h ⊢
  rw [prod,height]
  rw [show a+b-2+(z-1+height l)=w+(z-1) by unfold w;omega,mul_assoc z]
  refine (Nat.mul_le_mul_left 4 hs).trans ?_
  rw [mul_left_comm]
  exact Nat.mul_le_mul_left z h

theorem after (h : tall a b l = true) (ha : 2≤a) (hb : a≤b) (hn : ∀ i, 2 ≤ n i)
    (hl : ∀ i ∈ T, n i ≤ a)
    (hx : Axes n S l) (hd : Disjoint T S) :
    ∃ v, Axes n (T ∪ S) v ∧ tall a b v = true := by
  induction T using Finset.induction_on with
  | empty => rw [empty_union];exact ⟨l,hx,h⟩
  | @insert i T hi ih =>
    obtain ⟨hz,hd'⟩ := disjoint_insert_left.mp hd
    obtain ⟨v,hv,he⟩ := ih (fun j hj => hl j (mem_insert_of_mem hj)) hd'
    rw [insert_union]
    exact ⟨_,.step (by simp [hi,hz]) hv,grow_tall he ha hb (hn _) (hl _ (mem_insert_self ..))⟩

theorem walk {m v : ℕ} (ha : 2≤a) (hb : a≤b) (hn : ∀ i, 2 ≤ n i)
    (h : visit a b m v l = true) (ht : ∀ i ∈ T, n i ≤ v) (hu : v ≤ a)
    (hx : Axes n S l) (hd : Disjoint T S) :
    ∃ u, Axes n (T ∪ S) u ∧ (tall a b u = true ∨ line a b u = true) := by
  induction m generalizing T S l v with
  | zero =>
    obtain ⟨_,hv,he⟩ := after (show tall a b l = true from h) ha hb hn
      (fun j hj => (ht j hj).trans hu) hx hd
    exact ⟨_,hv,Or.inl he⟩
  | succ m ih =>
    rw [visit,Bool.or_eq_true,Bool.and_eq_true] at h
    rcases h with h|⟨hg,h⟩
    · obtain ⟨_,hv,he⟩ := after h ha hb hn (fun j hj => (ht j hj).trans hu) hx hd
      exact ⟨_,hv,Or.inl he⟩
    by_cases ht' : T=∅
    · subst T;rw [empty_union];exact ⟨l,hx,Or.inr hg⟩
    obtain ⟨i,hi,hi'⟩ := exists_max_image T n (ne_empty_iff_nonempty.mp ht')
    have h₁ := hn i
    have h₂ := ht i hi
    have hv := Twin.Check.all h (n i-2) (by omega)
    rw [Nat.sub_add_cancel h₁] at hv
    have hz : i ∉ S := disjoint_left.mp hd hi
    have hd' : Disjoint (T.erase i) (insert i S) :=
      disjoint_insert_right.mpr ⟨notMem_erase i T,hd.mono_left (erase_subset ..)⟩
    have he := ih hv (fun j hj => hi' j (mem_of_mem_erase hj)) (h₂.trans hu) (.step hz hx) hd'
    rwa [union_insert,← insert_union,insert_erase hi] at he

end RankCompetition.TR05.Jet.Edge
