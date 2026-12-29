module

public import RankCompetition.TR05.JetTriangleLiftTree
public import RankCompetition.TR05.JetTwinRoll

/-!
The finite tests cover every actual ordering of the shorter factors.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

namespace Triangle.Lift
open RankCompetition.TR05.Group RankCompetition.TR05.Group.Block
variable {d t k r c : ℕ} {n : Fin d → ℕ} {S T : Finset (Fin d)} {p : Full n} {i : Fin d}

open Replicate Circuit Plane
open Twin.Test (Axes prod height upper)
variable {l : List ℕ} {a b : ℕ}

theorem grow_past (h : past a b c l = true) (ha : 2≤a) (hb : 3 ≤ b) {z : ℕ} (hc : 2 ≤ z) (hl : z ≤ b) :
    past a b c (z::l) = true := by
  have he : width a b c (z::l) = width a b c l+(z-1) := by unfold width;rw [height];omega
  have hm : mass a b c (z::l) = z*mass a b c l := by unfold mass;rw [prod,mul_assoc]
  have hp : b ≤ width a b c l := by unfold width;omega
  have hs := Replicate.grow (by omega : 3 ≤ width a b c l) (hl.trans hp) (by omega : 1≤z)
  rw [past,decide_eq_true_eq,he,hm]
  rw [past,decide_eq_true_eq] at h
  apply le_trans (Nat.mul_le_mul_right b hs)
  rw [mul_assoc]
  exact Nat.mul_le_mul_left z h

theorem all_after (h : past a b c l = true) (ha : 2≤a) (hb : 3 ≤ b) (hn : ∀ i, 2 ≤ n i) (hl : ∀ i, n i ≤ b)
    (hx : Axes n S l) (hd : Disjoint T S) :
    ∃ v, Axes n (T ∪ S) v ∧ past a b c v = true := by
  induction T using Finset.induction_on with
  | empty => rw [empty_union];exact ⟨l,hx,h⟩
  | @insert i T hi ih =>
    obtain ⟨hz,hd'⟩ := disjoint_insert_left.mp hd
    obtain ⟨v,hv,he⟩ := ih hd'
    rw [insert_union]
    exact ⟨_,.step (by simp [hi,hz]) hv,grow_past he ha hb (hn _) (hl _)⟩

theorem walk {m u : ℕ} (ha : 2≤a) (hb : 3 ≤ b) (hn : ∀ i, 2 ≤ n i) (hl : ∀ i, n i ≤ b)
    (h : visit a b c m u l = true) (ht : ∀ i ∈ T, n i ≤ u)
    (hx : Axes n S l) (hd : Disjoint T S) :
    ∃ v, Axes n (T ∪ S) v ∧ (past a b c v = true ∨ last a b c v = true) := by
  induction m generalizing T S l u with
  | zero =>
    obtain ⟨v,hv,he⟩ := all_after (show past a b c l = true from h) ha hb hn hl hx hd
    exact ⟨v,hv,Or.inl he⟩
  | succ m ih =>
    rw [visit,Bool.or_eq_true,Bool.and_eq_true] at h
    rcases h with h|⟨hg,h⟩
    · obtain ⟨v,hv,he⟩ := all_after h ha hb hn hl hx hd
      exact ⟨v,hv,Or.inl he⟩
    by_cases ht' : T=∅
    · subst T;rw [empty_union];exact ⟨l,hx,Or.inr hg⟩
    obtain ⟨i,hi,ha⟩ := exists_max_image T n (ne_empty_iff_nonempty.mp ht')
    have h₁ := hn i
    have h₂ := ht i hi
    have hv := Twin.Check.all h (n i-2) (by omega)
    rw [Nat.sub_add_cancel h₁] at hv
    have hi' : i ∉ S := disjoint_left.mp hd hi
    have hd' : Disjoint (T.erase i) (insert i S) :=
      disjoint_insert_right.mpr ⟨notMem_erase i T,hd.mono_left (erase_subset ..)⟩
    have he := ih hv (fun j hj => ha j (mem_of_mem_erase hj)) (.step hi' hx) hd'
    rwa [union_insert,← insert_union,insert_erase hi] at he

theorem run_ok (hn : ∀ i, 2 ≤ n i)
    (he : (∑ j ∈ S, (n j-1)) = a+b+c-3) (hf : (∏ j ∈ S, n j) = a*b*c)
    (h₀ : ∀ t, base a b c k t = true → ExistsAt p S t k)
    (hx : Axes n T l) (hd : Disjoint T S) (h : run a b c k l t = true) :
    ExistsAt p (T ∪ S) t (prod l*k) := by
  induction hx generalizing t with
  | nil =>
    rw [empty_union,prod,one_mul]
    exact h₀ t h
  | @step i T l hi hx ih =>
    obtain ⟨hi',hd'⟩ := disjoint_insert_left.mp hd
    rw [run,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at h
    have hh := ih hd' h.2
    rw [insert_union,prod,mul_assoc]
    apply Twin.grow hh (by simp [hi,hi']) ((by decide : 0 < 2).trans_le (hn i)) h.1.1
    rw [sum_union hd',prod_union hd',hx.count.1,hx.count.2.1,he,hf]
    exact h.1.2

end Triangle.Lift

end RankCompetition.TR05.Jet
