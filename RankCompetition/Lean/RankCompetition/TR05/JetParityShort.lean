module

public import RankCompetition.TR05.JetParityTree
public import RankCompetition.TR05.JetParityFrame
public import RankCompetition.TR05.JetBinomialMark3_3_6_5
public import RankCompetition.TR05.JetBinomialMark5_5_12_13

/-!
Interpret the small formal tests in the chart at an arbitrary given point.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
namespace RankCompetition.TR05.Jet.Edge.Balance

open Module RankCompetition.TR05.Group RankCompetition.TR05.Group.Block
open Replicate Plane
variable {d t k r : ℕ} {n : Fin d → ℕ} {S T : Finset (Fin d)} {p : Full n} {i : Fin d}
variable {a b c j w u z M P : ℕ}
open Twin.Test (Axes height prod upper)
variable {l : List ℕ}

theorem walk {m v : ℕ} (ha : 2≤a) (hb : a≤b) (hn : ∀ i, 2 ≤ n i)
    (h : search a b m v l = true) (ht : ∀ i ∈ T, n i ≤ v) (hu : v ≤ a)
    (hx : Axes n S l) (hd : Disjoint T S) :
    ∃ u, Axes n (T ∪ S) u ∧ (tall a b u = true ∨ localFit a b u = true) := by
  induction m generalizing T S l v with
  | zero =>
    obtain ⟨_,hv,he⟩ := after (show tall a b l = true from h) ha hb hn
      (fun j hj => (ht j hj).trans hu) hx hd
    exact ⟨_,hv,Or.inl he⟩
  | succ m ih =>
    rw [search,Bool.or_eq_true,Bool.and_eq_true] at h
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


theorem flag_ok (h : flag a b c t = true) :
    2≤t ∧ Binomial.Certified ![a,b,c] t := by
  simp only [flag,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at h
  rcases h with h|h
  all_goals obtain ⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩ := h
  · exact ⟨by decide,Binomial.Mark3_3_6_5.result⟩
  exact ⟨by decide,Binomial.Mark5_5_12_13.result⟩

theorem run_ok (p : Full n) (hn : ∀ i, 2 ≤ n i) (B : Three S)
    (hab : n B.x ≤ n B.y) (hc : n B.x+n B.y ≤ n B.z)
    (hx : Axes n T l) (hd : Disjoint T S)
    (h : run (n B.x) (n B.y) (n B.z) k l t = true) :
    ExistsAt p (T ∪ S) t (prod l*k) := by
  induction hx generalizing t with
  | nil =>
    rw [empty_union,prod,one_mul]
    simp only [run,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨rfl,hb⟩,ht⟩,hu⟩ | ⟨rfl,h⟩
    · exact (upper_half p hn B hab hb hc).down ht hu
    exact Binomial.triple p (MaxAxis.flip23 (MaxAxis.flip12 B)) (flag_ok h).1 (flag_ok h).2
  | @step i T l hi hx ih =>
    obtain ⟨hi',hd'⟩ := disjoint_insert_left.mp hd
    rw [run,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at h
    have hh := ih hd' h.2
    rw [insert_union,prod,mul_assoc]
    apply Twin.grow hh (by simp [hi,hi']) ((by decide : 0 < 2).trans_le (hn i)) h.1.1
    obtain ⟨he,hf⟩ := Triangle.Lift.index_eq hn B
    rw [sum_union hd',prod_union hd',hx.count.1,hx.count.2.1,he,hf]
    exact h.1.2

end RankCompetition.TR05.Jet.Edge.Balance
