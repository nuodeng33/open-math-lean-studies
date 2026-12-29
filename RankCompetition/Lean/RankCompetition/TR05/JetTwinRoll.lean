module

public import RankCompetition.TR05.JetTwinWalk
public import RankCompetition.TR05.JetTwinGrow

/-!
Soundness of repeated extensions when the row demand changes at every step.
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

theorem run_ok (hn : ∀ i, 2 ≤ n i)
    (he : (∑ j ∈ S, (n j-1)) = b+b+a-3) (hf : (∏ j ∈ S, n j) = b*b*a)
    (h₀ : ∀ t, base a b k t = true → ExistsAt p S t k)
    (hx : Axes n T l) (hd : Disjoint T S) (h : run a b k l t = true) :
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
    apply grow hh (by simp [hi,hi']) ((by decide : 0 < 2).trans_le (hn i)) h.1.1
    rw [sum_union hd',prod_union hd',hx.count.1,hx.count.2.1,he,hf]
    exact h.1.2

theorem roof_bound (h : 2 ≤ t) (hb : 0 < b) :
    (t-1)/b+1 = upper t b := by
  have h₁ := Nat.mod_add_div t b
  have h₂ := Nat.mod_lt t hb
  have h₃ := Nat.mod_add_div (t-1) b
  have h₄ := Nat.mod_lt (t-1) hb
  unfold upper
  split
  · have hu : (t-1)/b < t/b := by
      apply Nat.lt_of_mul_lt_mul_left (a:=b)
      omega
    by_contra! he
    have hv := Nat.mul_le_mul_left b (show (t-1)/b+2 ≤ t/b by omega)
    rw [mul_add] at hv
    omega
  next hz =>
    have hl : b*(t/b) ≤ t-1 := by omega
    have h₅ : t/b ≤ (t-1)/b := (Nat.le_div_iff_mul_le hb).mpr (by rw [mul_comm];exact hl)
    have h₆ : (t-1)/b ≤ t/b := Nat.div_le_div_right (Nat.sub_le t 1)
    omega

end Test

end Twin

end RankCompetition.TR05.Jet
