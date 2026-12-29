module

public import RankCompetition.TR05.JetTwinMargin
public import RankCompetition.TR05.JetTwinRise

/-!
Use the number of omitted factors as the rounding allowance.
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

variable {a b u : ℕ}

theorem repeat_wide (hn : ∀ j, 2 ≤ n j) (hs : Disjoint T S)
    (he : (∑ j ∈ S, (n j-1)) = b+b+a-3) (hf : (∏ j ∈ S, n j) = b*b*a)
    (hT : (∑ j ∈ T, (n j-1)) = u)
    (ha : 2 ≤ a) (hz : a ≤ 23) (hb : 64 ≤ b) (hu : u ≤ b)
    (hr : r*(b+b+a-2+u) ≤ (∏ j ∈ T, n j)*(b*b*a))
    (h : ExistsAt p S (b*b*a/(b+b+a-2)) (2*a))
    (hm : ∀ j ∈ T, n j ≤ a) (hx : 5 ≤ T.card*a) :
    Reaches p (T ∪ S) r := by
  have hcard (R : Finset (Fin d)) : R.card ≤ ∑ j ∈ R, (n j-1) := by
    simpa using sum_le_sum (s:=R) (f:=fun _ => 1) (g:=fun j => n j-1)
      (fun j _ => by have := hn j;omega)
  have ht (i) (hi : i ∈ T) : T.card+(n i-1) ≤ u+1 := by
    have h₁ := hcard (T.erase i)
    rw [card_erase_of_mem hi] at h₁
    have h₂ := add_sum_erase T (fun j => n j-1) hi
    omega
  have hs' : u ≤ T.card*a := by
    rw [← hT]
    simpa using sum_le_sum (s:=T) (f:=fun j => n j-1) (g:=fun _ => a)
      (fun j hj => (Nat.sub_le _ _).trans (hm j hj))
  have hv : 0 < T.card := by
    by_contra! hk
    rw [show T.card=0 by omega,zero_mul] at hx
    omega
  obtain ⟨hm,h₀⟩ := wide_margin ha hz hb hu hv hs' hx
  have h₁ := hcard T
  have hh : (∑ j ∈ S, (n j-1))+1=b+b+a-2 := by omega
  have hv := climb (k:=2*a) (p:=p) hn hs hT.le ht (by omega) (by omega)
    hf hm h₀ (by rwa [hh])
  exact ⟨_,_,Nat.le_succ_of_le ((Nat.le_div_iff_mul_le (by omega : 0 < b+b+a-2+u)).mpr hr),hv⟩

end Twin

end RankCompetition.TR05.Jet
