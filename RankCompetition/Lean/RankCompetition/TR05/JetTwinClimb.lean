module

public import RankCompetition.TR05.JetTwinRound
public import RankCompetition.TR05.JetCopiesGrid
public import RankCompetition.TR05.JetCopiesCount
public import RankCompetition.TR05.JetMaxOrder

/-!
Shorten the repeated lists after each extension to keep rounding local to the current axis.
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

variable {M P w u : ℕ}

theorem next_le (hP : 0<P) {a : ℕ} (ha : 0<a) :
    a*M/P+1 ≤ a*(M/P+1) := by
  have h : M < (M/P+1)*P := by rw [Nat.succ_mul];exact Nat.lt_div_mul_add hP
  exact (Nat.div_lt_iff_lt_mul hP).mpr (by
    rw [mul_assoc]; exact Nat.mul_lt_mul_of_pos_left h ha)

theorem climb (hn : ∀ j, 2 ≤ n j) (ht : Disjoint T S)
    (hs : (∑ j ∈ T, (n j-1)) ≤ u)
    (hw : ∀ i ∈ T, w+(n i-1) ≤ u+1) (hw₀ : w ≤ u)
    (hP : (∑ j ∈ S, (n j-1))+1+u=P) (hM : (∏ j ∈ S, n j) = M)
    (hm : P ≤ M) (h₀ : P*(P+w*k) ≤ w*M)
    (h : ExistsAt p S (M/((∑ j ∈ S, (n j-1))+1)) k) :
    ExistsAt p (T ∪ S) ((∏ j ∈ T, n j)*M/P+1) ((∏ j ∈ T, n j)*k) := by
  have hp : 0<P := by omega
  induction T using Finset.induction_on with
  | empty =>
    rw [prod_empty,one_mul,one_mul,empty_union]
    obtain ⟨ha,hb⟩ := base_cost (by omega) hp hm h₀ hw₀ hP
    exact h.down ha hb
  | @insert i T hi ih =>
    obtain ⟨hi',ht'⟩ := disjoint_insert_left.mp ht
    rw [sum_insert hi] at hs
    have ha := hn i
    have hh := ih ht' (by omega) (fun j hj => hw j (mem_insert_of_mem hj))
    let v := ∑ j ∈ T, (n j-1)
    let D := ∏ j ∈ T, n j
    let e := u+1-(n i-1+v)
    have hD : v+1 ≤ D := Replicate.at_least (fun j _ => le_trans (by decide : 1 ≤ 2) (hn j))
    have hd : 0 < D := by omega
    have he : 1 ≤ e := by unfold e v;omega
    have hu : w ≤ D*e := by
      have hw' := hw i (mem_insert_self _ _)
      have h₁ : w ≤ v+e := by unfold e;omega
      have h₂ := Nat.mul_le_mul_left v he
      rw [mul_one] at h₂
      have h₃ := Nat.mul_le_mul_right e hD
      rw [Nat.succ_mul] at h₃
      omega
    have hg := (ceiling hp hm hd h₀ hu
      (show n i-1+(v+∑ j ∈ S, (n j-1))+e = P by unfold e v;omega)).2
    have hj := hh.more (by simp [hi,hi'] : i ∉ T ∪ S) (by omega) (by
      rw [sum_union ht',prod_union ht',hM]
      exact hg)
    rw [prod_insert hi,insert_union,mul_assoc,mul_assoc]
    have h₂ : P ≤ n i*(D*M) := calc
      P ≤ M := hm
      _ ≤ D*M := (one_mul M).ge.trans (Nat.mul_le_mul_right _ hd)
      _ ≤ n i*(D*M) := (one_mul _).ge.trans (Nat.mul_le_mul_right _ (by omega))
    have h₃ : 1 ≤ n i*(D*M)/P := (Nat.le_div_iff_mul_le hp).mpr (by rw [one_mul];exact h₂)
    exact hj.down (Nat.succ_le_succ h₃) (next_le hp (by omega))

end Twin

end RankCompetition.TR05.Jet
