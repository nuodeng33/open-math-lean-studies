module

public import RankCompetition.TR05.JetTriangleLiftMargin
public import RankCompetition.TR05.JetTriangleLiftPlenty
public import RankCompetition.TR05.JetTriangleLiftLast
public import RankCompetition.TR05.JetTwinLargeRise

/-!
Arbitrary additional dimensions above the threshold of the finite test.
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
variable {a b u w : ℕ}

theorem repeat_all (hn : ∀ j, 2 ≤ n j) (hs : Disjoint T S)
    (he : (∑ j ∈ S, (n j-1)) = a+b+c-3) (hf : (∏ j ∈ S, n j) = a*b*c)
    (hT : (∑ j ∈ T, (n j-1)) = u)
    (hc : 3 ≤ c) (ha : c ≤ a) (hl : a < b) (hb : b+2 ≤ a+c) (hu : u ≤ a)
    (hr : r*(a+b+c-2+u) ≤ (∏ j ∈ T, n j)*(a*b*c))
    (h : ExistsAt p S (top a b c) (budget a b c))
    (hw : w ≤ T.card)
    (hm : (a+b+c-2+u)*((a+b+c-2+u)+w*budget a b c) ≤ w*(a*b*c)) :
    Twin.Reaches p (T ∪ S) r := by
  have hcard (R : Finset (Fin d)) : R.card ≤ ∑ j ∈ R, (n j-1) := by
    simpa using sum_le_sum (s:=R) (f:=fun _ => 1) (g:=fun j => n j-1)
      (fun j _ => by have := hn j;omega)
  have ht (i) (hi : i ∈ T) : w+(n i-1) ≤ u+1 := by
    have h₁ := hcard (T.erase i)
    rw [card_erase_of_mem hi] at h₁
    have h₂ := add_sum_erase T (fun j => n j-1) hi
    omega
  have h₁ := hcard T
  have hh : (∑ j ∈ S, (n j-1))+1=a+b+c-2 := by omega
  have hh' : a+b+c-2+u ≤ a*b*c := by
    have h₀ := Nat.mul_le_mul_left a (show 4 ≤ b by omega)
    have h₂ := Nat.mul_le_mul_right (a*b) hc
    nlinarith only [h₀,h₂,show a+b+c-2+u ≤ 5*a by omega, Nat.zero_le a]
  have hv := Twin.climb (p:=p) hn hs hT.le ht (by omega) (by omega) hf hh' hm (by rw [hh];exact h)
  exact ⟨_,_,Nat.le_succ_of_le ((Nat.le_div_iff_mul_le
    (by omega : 0 < a+b+c-2+u)).mpr hr),hv⟩

theorem scale (hn : ∀ j, 2 ≤ n j) (hs : Disjoint T S)
    (he : (∑ j ∈ S, (n j-1)) = a+b+c-3) (hf : (∏ j ∈ S, n j) = a*b*c)
    (hT : (∑ j ∈ T, (n j-1)) = u) (hp : 0 < T.card)
    (hc : 3 ≤ c) (ha : c ≤ a) (hl : a < b) (hb : b+2 ≤ a+c)
    (hm : ∀ j ∈ T, n j ≤ c)
    (hr : r*(a+b+c-2+u) ≤ (∏ j ∈ T, n j)*(a*b*c))
    (h : ExistsAt p S (top a b c) (budget a b c))
    (hd : easy a b c = true ∨ (96≤a ∧ c≤47)) :
    Twin.Reaches p (T ∪ S) r ∨ (a+b+c-2+u)^2*b ≤ (∏ j ∈ T, n j)*(a*b*c) := by
  have hm' : u ≤ T.card*(c-1) := by
    rw [← hT]
    simpa using sum_le_sum (s:=T) (f:=fun j => n j-1) (g:=fun _ => c-1)
      (fun j hj => Nat.sub_le_sub_right (hm j hj) _)
  by_cases hv : u ≤ a
  · left
    rcases hd with hd|⟨hd,hc'⟩
    · obtain ⟨w,_,hw,h₀⟩ := easy_margin hd hv hp hm'
      exact repeat_all hn hs he hf hT hc ha hl hb hv hr h hw h₀
    by_cases hx : 5 ≤ T.card*c
    · obtain ⟨w,_,hw,h₀⟩ := long_margin hd hc' hl hb hv hp hm' hx
      exact repeat_all hn hs he hf hT hc ha hl hb hv hr h hw h₀
    have hg : T.card = 1 ∧ c ≤ 4 := by
      have ht := Nat.mul_le_mul_left T.card hc
      have ht' := Nat.mul_le_mul_right c (show 1 ≤ T.card by omega)
      rw [one_mul] at ht'
      omega
    obtain ⟨i,rfl⟩ := card_eq_one.mp hg.1
    have hni := hm i (mem_singleton_self _)
    rw [sum_singleton] at hT
    rw [prod_singleton,← hT] at hr
    rw [singleton_union]
    rw [budget,ite_eq_right (by omega : ¬a ≤ c+4)] at h
    obtain ⟨t,ht,hw,hh,hy⟩ := fourth hd hc hg.2 hl hb (hn i) hni hr
    exact ⟨_,_,hw,(h.down ht hh).more (disjoint_singleton_left.mp hs)
      (by have := hn i;omega) (by rw [he,hf];exact hy)⟩
  right
  apply Lift.over hn hT hm ha hb hc _ (by omega)
  rcases hd with hd|⟨hd,hc'⟩
  · simp only [easy,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at hd
    exact hd.1.1
  exact .inr ⟨by omega,(show 100 ≤ 3*96 by decide).trans (Nat.mul_le_mul hc hd)⟩

end Triangle.Lift

end RankCompetition.TR05.Jet
