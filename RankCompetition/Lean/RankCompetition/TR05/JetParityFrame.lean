module

public import RankCompetition.TR05.JetParityCost
public import RankCompetition.TR05.JetEdgeFrame
public import RankCompetition.TR05.JetOddHalf
public import RankCompetition.TR05.JetTerminalFlexWitness

/-!
Use a half-product rounded up in the three original factors and after adjoining each new factor.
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

theorem upper_half (p : Full n) (hn : ∀ i, 2≤n i) (B : Three S)
    (hab : n B.x≤n B.y) (hb : 4≤n B.y) (hc : n B.x+n B.y ≤ n B.z) :
    ExistsAt p S ((n B.x*n B.y+1)/2) (n B.x) := by
  have ha := hn B.x
  by_cases h : n B.x*n B.y%2=0
  · rw [show (n B.x*n B.y+1)/2=n B.x*n B.y/2 by omega]
    exact half_frame p hn B hab hb (by omega)
  rw [Nat.mul_mod] at h
  obtain ⟨hx,hy⟩ : n B.x%2=1 ∧ n B.y%2=1 := by
    by_cases hx : n B.x%2=0
    · simp [hx] at h
    by_cases hy : n B.y%2=0
    · simp [hy] at h
    omega
  obtain ⟨D,H⟩ := Terminal.odd_half (by omega) hab (by omega) hx hy hc
  let T := MaxAxis.flip23 (MaxAxis.flip12 B)
  refine ⟨Fin (n B.x),inferInstance,D.n,H.pos,H.count,(Fintype.card_fin _).le,
    H.fewer,?_⟩
  rw [frame_iff _ H.pos,H.count,card_coord]
  exact Terminal.Net.Flexible.fit T p (hn B.y) (by change n B.y≤n B.z;omega) (Fintype.card_fin _) H

theorem grow_half (hn : ∀ i, 2≤n i) (ht : Disjoint T S)
    (ha : 3 ≤ a) (hb : 11 ≤ b) (hm : ∀ i∈T,n i≤a)
    (hs : (∑ i∈S,(n i-1))=a+b+c-3) (hf : (∏ i∈S,n i)=a*b*c)
    (hw : (∑ i∈T,(n i-1)) ≤ u) (hu : c=a+b-2+u)
    (h : ExistsAt p S ((a*b+1)/2) a) :
    ExistsAt p (T ∪ S) (((∏ i∈T,n i)*(a*b)+1)/2) ((∏ i∈T,n i)*a) := by
  induction T using Finset.induction_on with
  | empty => simpa using h
  | @insert i T hi ih =>
    obtain ⟨hi',ht'⟩ := disjoint_insert_left.mp ht
    rw [sum_insert hi] at hw
    have he := hn i
    have hx := ih ht' (fun j hj => hm j (mem_insert_of_mem hj)) (by omega)
    have hv := Replicate.at_least (n:=n) (T:=T) (fun j _ => by have := hn j;omega)
    have hd : 1≤∏ j∈T,n j := by omega
    have hi₁ := hm i (mem_insert_self _ _)
    have hy := hx.more (by simp [hi,hi'] : i∉T ∪ S) (by omega) (by
      rw [sum_union ht',prod_union ht',hs,hf,← add_assoc]
      exact cost ha hb hd (by omega) hi₁ hu hv hw)
    rw [insert_union,prod_insert hi,mul_assoc (n i) _ a]
    have h₁ : 4 ≤ a*b := by nlinarith
    have h₂ : 1 ≤ n i * (∏ j∈T,n j) := le_trans (by decide : 1 ≤ 2*1) (Nat.mul_le_mul he hd)
    have h₃ := Nat.mul_le_mul h₂ h₁
    exact hy.down (by omega) grow_length

end RankCompetition.TR05.Jet.Edge.Balance
