module

public import RankCompetition.TR05.JetTwinRise
public import RankCompetition.TR05.JetTwinBinary

/-!
For short axes, reduce the original dimension inequality to either a full frame or the largest-axis bound.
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

theorem small_choice (hn : ∀ j, 2 ≤ n j) (hs : Disjoint T S)
    (he : (∑ j ∈ S, (n j-1)) = b+b+a-3) (hf : (∏ j ∈ S, n j) = b*b*a)
    (hT : (∑ j ∈ T, (n j-1)) = u)
    (ha : 2 ≤ a) (hz : a ≤ 17) (hb : 2048 ≤ b) (hm : ∀ i ∈ T, n i ≤ a)
    (hr : r*(b+b+a-2+u) ≤ (∏ j ∈ T, n j)*(b*b*a))
    (h : ExistsAt p S (b*b*a/(b+b+a-2)) a) :
    Reaches p (T ∪ S) r ∨ (0 < T.card ∧
      ((b+b+a-2+u)^2*b ≤ (∏ j ∈ T, n j)*(b*b*a) ∨
        (r+((r-1)/b+1)*(b+a-2+u-1))*b ≤ (∏ j ∈ T, n j)*(b*b*a))) := by
  by_cases ht : T=∅
  · subst T
    simp only [sum_empty] at hT
    subst u
    rw [prod_empty,one_mul,add_zero] at hr
    rw [empty_union]
    exact Or.inl ⟨_,_,(Nat.le_div_iff_mul_le (by omega : 0<b+b+a-2)).mpr hr,h⟩
  have ht' : 0 < T.card := card_pos.mpr (ne_empty_iff_nonempty.mp ht)
  by_cases hu : 8*u ≤ b
  · have hop (w : ℕ) := rise (w:=w) hn hs he hf hT ha hz hb hu hr h
    by_cases hl : 5 ≤ a
    · exact Or.inl (hop (w:=1) (by decide) (by omega) ht')
    by_cases h₂ : 3 ≤ a
    · by_cases hsmall : T.card = 1
      · obtain ⟨j,hj⟩ := card_eq_one.mp hsmall
        subst T
        rw [sum_singleton] at hT
        subst u
        rw [prod_singleton] at hr
        rw [singleton_union]
        exact Or.inl (single hn (disjoint_singleton_left.mp hs) he hf h₂ (by omega) (by omega)
          (hm _ (mem_singleton_self _)) hr h)
      exact Or.inl (hop (w:=2) (by decide) (by omega) (by omega))
    by_cases h₃ : 3 ≤ T.card
    · exact Or.inl (hop (w:=3) (by decide) (by omega) h₃)
    obtain rfl : a=2 := by omega
    have ha' : ∀ j ∈ T, n j = 2 := fun j hj => (hm j hj).antisymm (hn j)
    have hv : (∏ j ∈ T, n j) = 2^T.card := by
      rw [prod_congr (s₂:=T) (g:=fun _ => 2) rfl ha',prod_const]
    have hs' : u=T.card := by
      rw [← hT,sum_congr (s₂:=T) (g:=fun _ => 1) rfl (fun j hj => by rw [ha' j hj])]
      simp
    rw [hs'] at hr ⊢
    rw [hv,Nat.add_sub_cancel] at hr
    refine Or.inr ⟨ht',Or.inr ?_⟩
    rw [hv,Nat.add_sub_cancel]
    have hh := Nat.mul_le_mul_right b (tiny (by omega : 64 ≤ b) ht' (by omega) hr)
    exact hh.trans (by ring_nf;exact le_rfl)
  have hv := quadratic (T:=T) (g:=n) (fun j _ => hn j) (fun j hj => (hm j hj).trans hz)
  rw [hT] at hv
  exact Or.inr ⟨ht',Or.inl (many ha hz hb (by omega) hv)⟩

end Twin

end RankCompetition.TR05.Jet
