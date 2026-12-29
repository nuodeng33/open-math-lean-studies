module

public import RankCompetition.TR05.JetTwinTree
public import RankCompetition.TR05.JetCopiesCount
public import RankCompetition.TR05.JetMaxOrder

/-!
Every actual set of dimensions has a branch, including all the dimensions beyond an early exit.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

namespace Twin
open RankCompetition.TR05.Group RankCompetition.TR05.Group.Block
variable {d t k r c : ℕ} {n : Fin d → ℕ} {S T : Finset (Fin d)} {p : Full n} {i : Fin d}

open Replicate Circuit Plane

namespace Test
variable {l : List ℕ} {a b : ℕ}

inductive Axes (n : Fin d → ℕ) : Finset (Fin d) → List ℕ → Prop
  | nil : Axes n ∅ []
  | step {i : Fin d} {T l} (hi : i ∉ T) (h : Axes n T l) :
      Axes n (insert i T) (n i :: l)

theorem Axes.count (h : Axes n T l) :
    (∑ i ∈ T, (n i-1)) = height l ∧ (∏ i ∈ T, n i) = prod l ∧ T.card = l.length := by
  induction h with
  | nil => simp [height,prod]
  | step hi _ ih =>
    rw [sum_insert hi,prod_insert hi,card_insert_of_notMem hi,ih.1,ih.2.1,ih.2.2]
    exact ⟨rfl,rfl,rfl⟩

theorem grow_past (h : past a b l = true) (hb : 3 ≤ b) {c : ℕ} (hc : 2 ≤ c) (hl : c ≤ b) :
    past a b (c::l) = true := by
  have he : width a b (c::l) = width a b l+(c-1) := by unfold width;rw [height];omega
  have hm : mass a b (c::l) = c*mass a b l := by unfold mass;rw [prod,mul_assoc]
  have hp : b ≤ width a b l := by unfold width;omega
  have hs := Replicate.grow (by omega : 3 ≤ width a b l) (hl.trans hp) (by omega : 1≤c)
  rw [past,decide_eq_true_eq,he,hm]
  rw [past,decide_eq_true_eq] at h
  apply le_trans (Nat.mul_le_mul_right b hs)
  rw [mul_assoc]
  exact Nat.mul_le_mul_left c h

theorem all_after (h : past a b l = true) (hb : 3 ≤ b) (hn : ∀ i, 2 ≤ n i) (hl : ∀ i, n i ≤ b)
    (hx : Axes n S l) (hd : Disjoint T S) :
    ∃ v, Axes n (T ∪ S) v ∧ past a b v = true := by
  induction T using Finset.induction_on with
  | empty => rw [empty_union];exact ⟨l,hx,h⟩
  | @insert i T hi ih =>
    obtain ⟨hz,hd'⟩ := disjoint_insert_left.mp hd
    obtain ⟨v,hv,he⟩ := ih hd'
    rw [insert_union]
    exact ⟨_,.step (by simp [hi,hz]) hv,grow_past he hb (hn _) (hl _)⟩

theorem walk {m u : ℕ} (hb : 3 ≤ b) (hn : ∀ i, 2 ≤ n i) (hl : ∀ i, n i ≤ b)
    (h : visit a b m u l = true) (ht : ∀ i ∈ T, n i ≤ u)
    (hx : Axes n S l) (hd : Disjoint T S) :
    ∃ v, Axes n (T ∪ S) v ∧ (past a b v = true ∨ last a b v = true) := by
  induction m generalizing T S l u with
  | zero =>
    obtain ⟨v,hv,he⟩ := all_after (show past a b l = true from h) hb hn hl hx hd
    exact ⟨v,hv,Or.inl he⟩
  | succ m ih =>
    rw [visit,Bool.or_eq_true,Bool.and_eq_true] at h
    rcases h with h|⟨hg,h⟩
    · obtain ⟨v,hv,he⟩ := all_after h hb hn hl hx hd
      exact ⟨v,hv,Or.inl he⟩
    by_cases ht' : T=∅
    · subst T;rw [empty_union];exact ⟨l,hx,Or.inr hg⟩
    obtain ⟨i,hi,ha⟩ := exists_max_image T n (ne_empty_iff_nonempty.mp ht')
    have h₁ := hn i
    have h₂ := ht i hi
    have hv := Check.all h (n i-2) (by omega)
    rw [Nat.sub_add_cancel h₁] at hv
    have hi' : i ∉ S := disjoint_left.mp hd hi
    have hd' : Disjoint (T.erase i) (insert i S) :=
      disjoint_insert_right.mpr ⟨notMem_erase i T,hd.mono_left (erase_subset ..)⟩
    have he := ih hv (fun j hj => ha j (mem_of_mem_erase hj)) (.step hi' hx) hd'
    rwa [union_insert,← insert_union,insert_erase hi] at he

end Test

end Twin

end RankCompetition.TR05.Jet
