module

public import RankCompetition.TR05.JetTwinClimb
public import RankCompetition.TR05.JetTwinVolume
public import RankCompetition.TR05.JetTwinFourth

/-!
Apply the truncated construction to the small third dimension, including a single extra axis.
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

variable {a b u w : ℕ}

def Reaches (p : Full n) (S : Finset (Fin d)) (r : ℕ) : Prop :=
  ∃ t k, r ≤ t ∧ ExistsAt p S t k

theorem rise (hn : ∀ j, 2 ≤ n j) (hs : Disjoint T S)
    (he : (∑ j ∈ S, (n j-1)) = b+b+a-3) (hf : (∏ j ∈ S, n j) = b*b*a)
    (hT : (∑ j ∈ T, (n j-1)) = u)
    (ha : 2 ≤ a) (hz : a ≤ 17) (hb : 2048 ≤ b) (hu : 8*u ≤ b)
    (hr : r*(b+b+a-2+u) ≤ (∏ j ∈ T, n j)*(b*b*a))
    (h : ExistsAt p S (b*b*a/(b+b+a-2)) a)
    (hw : w ≤ 3) (hx : 5 ≤ w*a) (hy : w ≤ T.card) :
    Reaches p (T ∪ S) r := by
  have hcard (R : Finset (Fin d)) : R.card ≤ ∑ j ∈ R, (n j-1) := by
    simpa using sum_le_sum (s:=R) (f:=fun _ => 1) (g:=fun j => n j-1)
      (fun j _ => by have := hn j;omega)
  have ht (i) (hi : i ∈ T) : w+(n i-1) ≤ u+1 := by
    have h₁ := hcard (T.erase i)
    rw [card_erase_of_mem hi] at h₁
    have h₂ := add_sum_erase T (fun j => n j-1) hi
    omega
  obtain ⟨hm,h₀⟩ := small_width ha hz hb hu hw hx
  have h₁ := hcard T
  have hh : (∑ j ∈ S, (n j-1))+1=b+b+a-2 := by omega
  have hv := climb (k:=a) (p:=p) hn hs hT.le ht (by omega) (by omega)
    hf hm h₀ (by rwa [hh])
  exact ⟨_,_,Nat.le_succ_of_le ((Nat.le_div_iff_mul_le (by omega : 0 < b+b+a-2+u)).mpr hr),hv⟩

theorem single (hn : ∀ j, 2 ≤ n j) (hi : i ∉ S)
    (he : (∑ j ∈ S, (n j-1)) = b+b+a-3) (hf : (∏ j ∈ S, n j) = b*b*a)
    (ha : 3 ≤ a) (hz : a ≤ 4) (hb : 2048 ≤ b)
    (hm : n i ≤ a) (hr : r*(b+b+a-2+(n i-1)) ≤ n i*(b*b*a))
    (h : ExistsAt p S (b*b*a/(b+b+a-2)) a) :
    Reaches p (insert i S) r := by
  have := hn i
  rw [show b+b+a-2+(n i-1) = 2*b+(a+n i-3) by omega] at hr
  obtain ⟨t,ht,hs,hb,hc⟩ := fourth ha hz (hn i) hm hb (by omega : a+n i-3+3=a+n i) hr
  exact ⟨_,_,hs,(h.down ht hb).more hi (by omega) (by rw [he,hf]; exact hc)⟩

end Twin

end RankCompetition.TR05.Jet
