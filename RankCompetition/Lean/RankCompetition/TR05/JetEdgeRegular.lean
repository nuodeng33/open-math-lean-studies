module

public import RankCompetition.TR05.JetEdgeSelect
public import RankCompetition.TR05.JetTwinRise

/-!
Repeat the half-product construction, rounding after each new factor.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
namespace RankCompetition.TR05.Jet.Edge

open Module RankCompetition.TR05.Group RankCompetition.TR05.Group.Block
open Replicate Plane
variable {d t k r : ℕ} {n : Fin d → ℕ} {S T : Finset (Fin d)} {p : Full n} {i : Fin d}
variable {a b c j l w u z M P : ℕ}

theorem climb_half (hn : ∀ j, 2 ≤ n j) (ht : Disjoint T S)
    (hs : (∑ j ∈ T, (n j-1)) = u)
    (he : (∑ j ∈ S, (n j-1)) = a+b+c-3) (hf : (∏ j ∈ S, n j) = a*b*c)
    (ha : 2 ≤ a) (hab : a ≤ b)
    (hr : r*(a+b+c-2+u) ≤ (∏ j ∈ T, n j)*(a*b*c))
    (hp : a+b+c-2+u ≤ a*b*c) (hu : a*b*c/(a+b+c-2+u)+1 ≤ a*b/2)
    (hw : w≤T.card) (hm : (a+b+c-2+u)*((a+b+c-2+u)+w*a) ≤ w*(a*b*c))
    (h : ExistsAt p S (a*b/2) a) : Twin.Reaches p (T ∪ S) r := by
  have hc (i) (hi : i∈T) : w+(n i-1) ≤ u+1 := by
    have h₁ : (T.erase i).card ≤ ∑ j∈T.erase i, (n j-1) := by
      simpa using sum_le_sum (s:=T.erase i) (f:=fun _ => 1) (g:=fun j => n j-1)
        (fun j _ => by have := hn j;omega)
    rw [card_erase_of_mem hi] at h₁
    have h₂ := add_sum_erase T (fun j => n j-1) hi
    omega
  have h₁ : 0 < a+b+c-2+u := by omega
  have h₂ : 1 ≤ a*b*c/(a+b+c-2+u) := (Nat.le_div_iff_mul_le h₁).mpr (by rwa [one_mul])
  obtain H := climb_from hn ht hs.le hc (by omega : (∑ j∈S,(n j-1))+1+u=a+b+c-2+u)
    hf hp hm (h.down (by omega) hu)
  exact ⟨_,_,Nat.le_succ_of_le ((Nat.le_div_iff_mul_le h₁).mpr hr),H⟩

theorem regular (hn : ∀ j, 2 ≤ n j) (ht : Disjoint T S)
    (hs : (∑ j ∈ T, (n j-1)) = u)
    (he : (∑ j ∈ S, (n j-1)) = a+b+c-3) (hf : (∏ j ∈ S, n j) = a*b*c)
    (hm : ∀ j ∈ T, n j ≤ a)
    (h₀ : 32 ≤ a ∨ 96 ≤ b) (ha : 2 ≤ a) (hab : a ≤ b)
    (hc : a+b-1 ≤ c) (hl : c < a+b-2+u)
    (hx : 5 ≤ T.card*a)
    (hr : r*(a+b+c-2+u) ≤ (∏ j ∈ T, n j)*(a*b*c))
    (h : ExistsAt p S (a*b/2) a) :
    Twin.Reaches p (T ∪ S) r ∨ (a+b+c-2+u)^2*c ≤ (∏ j ∈ T, n j)*(a*b*c) := by
  rcases choose_range hn hs hm h₀ ha hab hc hl hx with ⟨hp,hu,w,_,hw,hv⟩ | h'
  · exact Or.inl (climb_half hn ht hs he hf ha hab hr hp hu hw hv h)
  exact Or.inr h'

end RankCompetition.TR05.Jet.Edge
