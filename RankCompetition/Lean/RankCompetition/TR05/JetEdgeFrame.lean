module

public import RankCompetition.TR05.JetEdgeWalk
public import RankCompetition.TR05.JetEdgeHalf
public import RankCompetition.TR05.JetTriangleLiftLocal
public import RankCompetition.TR05.JetBinomialMark3_6_8_9
public import RankCompetition.TR05.JetBinomialMark3_8_10_12
public import RankCompetition.TR05.JetBinomialMark3_10_12_15

/-!
Real frames for all successful blocks of the descending test.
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

theorem half_frame (p : Full n) (hn : ∀ i, 2 ≤ n i) (B : Three S)
    (hab : n B.x ≤ n B.y) (hb : 4 ≤ n B.y) (hc : n B.x+n B.y-1 ≤ n B.z) :
    ExistsAt p S (n B.x*n B.y/2) (n B.x) := by
  have := hn B.x
  have H := half (hn B.x) hab hb (show n B.y+n B.x-1 ≤ n B.z by omega)
  exact Triangle.straight p hn (MaxAxis.flip23 (MaxAxis.flip12 B))
    (show n B.y ≤ n B.z by omega) H

theorem exception (h : exceptional a b c t = true) :
    2≤t ∧ Binomial.Certified ![a,b,c] t := by
  simp only [exceptional,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at h
  rcases h with ((h|h)|h)
  all_goals obtain ⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩ := h
  · exact ⟨by decide,Binomial.Mark3_6_8_9.result⟩
  · exact ⟨by decide,Binomial.Mark3_8_10_12.result⟩
  exact ⟨by decide,Binomial.Mark3_10_12_15.result⟩

theorem drop_fit (p : Full n) (hn : ∀ i, 2 ≤ n i) (B : Three S)
    (hab : n B.x ≤ n B.y) (hc : n B.x+n B.y-1 ≤ n B.z)
    (hx : Axes n T l) (hd : Disjoint T S)
    (h : descend (n B.x) (n B.y) (n B.z) k l t = true) :
    ExistsAt p (T ∪ S) t (prod l*k) := by
  induction hx generalizing t with
  | nil =>
    rw [empty_union,prod,one_mul]
    simp only [descend,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨rfl,hb⟩,ht⟩,hu⟩ | ⟨rfl,h⟩
    · exact (half_frame p hn B hab hb hc).down ht hu
    exact Binomial.triple p (MaxAxis.flip23 (MaxAxis.flip12 B)) (exception h).1 (exception h).2
  | @step i T l hi hx ih =>
    obtain ⟨hi',hd'⟩ := disjoint_insert_left.mp hd
    rw [descend,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at h
    have hh := ih hd' h.2
    rw [insert_union,prod,mul_assoc]
    apply Twin.grow hh (by simp [hi,hi']) ((by decide : 0 < 2).trans_le (hn i)) h.1.1
    obtain ⟨he,hf⟩ := Triangle.Lift.index_eq hn B
    rw [sum_union hd',prod_union hd',hx.count.1,hx.count.2.1,he,hf]
    exact h.1.2

end RankCompetition.TR05.Jet.Edge
