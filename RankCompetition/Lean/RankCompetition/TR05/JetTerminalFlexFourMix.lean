module

public import RankCompetition.TR05.JetTerminalFlexFourPayment

/-!
Complete the one-primary range using the two fixed permutations of four rows.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.TR05.Jet.Terminal

namespace Four

variable {B C r n k u p q m t d e l : ℕ}

theorem idle_eq {I : Type} [Fintype I] (D : Net I) (i : I)
    (hd : D.f i ≠ i) (ho : D.f i ∉ D.F i) (hf : D.f i ∉ D.F (D.f i))
    (hc : D.n i + D.n (D.f i) + D.slots i + m = ∑ j, D.n j) :
    (∑ j ∈ (D.busy i)ᶜ, D.n j) = m := by
  have h₁ : i ∉ D.inputs i := by simp [Net.inputs, ho]
  have h₂ : D.f i ∉ D.inputs i := by simp [Net.inputs, hf]
  have h₃ : (∑ j ∈ D.busy i, D.n j) = D.n i + D.n (D.f i) + D.slots i := by
    rw [Net.busy, sum_insert (by simp [h₁,Ne.symm hd]), sum_insert h₂, Net.slots, add_assoc]
  have h := sum_add_sum_compl (D.busy i) D.n
  rw [h₃] at h
  omega

namespace Scale

variable (S : Scale B C r)

theorem ready (i : Fin 4) : Ready (arrangement S.sizeAt) B C i := by
  let D := arrangement S.sizeAt
  let n := S.sizeAt i
  let m := S.sizeAt (primary i)
  let j := S.sizeAt (endAt i)
  let u := n+m-B
  have h : n+m = B+u ∧ B-j ≤ m ∧ u < B-j ∧ B-j ≤ n-u+1 ∧ n ≤ m+1 ∧
      fee n u + m ≤ (B-j)*(u+2+S.l) := S.inequalities i
  have hm : m < B := (S.limits (primary i)).2
  have hcost : D.cost B i = B-m-1 := by
    change (∑ t ∈ ({primary i} : Finset (Fin 4)), (B-S.sizeAt t-1)) = _
    rw [sum_singleton]
  have hr : D.rem B i = u := by
    rw [Net.rem,hcost]
    change n-1-(B-m-1)=u
    omega
  have hs : D.slots i = S.sizeAt (hit i) := by
    rw [Net.slots, inputs, sum_singleton]
    rfl
  have hg : D.gap C i = u+2+S.l := by
    have ht : n+m+j+S.sizeAt (hit i) = r :=
      (sum_four S.sizeAt i).trans S.count
    have := S.last
    rw [Net.gap,hs]
    change C-j-S.sizeAt (hit i)=_
    omega
  have ht : D.n i + D.n (D.f i) + D.slots i + m = ∑ j, D.n j := by
    rw [hs]
    change S.sizeAt i + S.sizeAt (endAt i) + S.sizeAt (hit i) + S.sizeAt (primary i) =
      ∑ j, S.sizeAt j
    rw [← sum_four S.sizeAt i]
    omega
  have hp := idle_eq D i (different i) (fun h => separate i (mem_singleton.mp h))
    (fun h => distinct (endAt i) (mem_singleton.mp h)) ht
  change Ready D B C i
  constructor
  · rw [hcost]
    change B-m-1+1 ≤ n
    omega
  · rw [Net.low, hr]
    change B-j ≤ B-(n-u)
    omega
  · rw [hr]
    exact h.2.2.1
  · rw [hr,hp]
    exact .inr ⟨h.2.2.2.1,h.2.2.2.2.1⟩
  · rw [hr,hg,hp]
    exact h.2.2.2.2.2

end Scale

theorem one (hb : 4 ≤ B) (hc : B+3 ≤ C) (he : ¬ (B=4 ∧ C=8))
    (hd : r*(B+C+2) ≤ 4*B*C) (hr : 2*B ≤ r) (hg : 3*r < 8*B-4) :
    ∃ D : Net (Fin 4), D.Flexible B C r := by
  obtain ⟨S⟩ := scale hb hc he hd hr hg
  refine ⟨arrangement S.sizeAt,pack _ S.count (by rw [Fintype.card_fin]; omega)
    (fun i => (S.limits i).1) (fun i => (S.limits i).2) different ?_ ?_ S.ready⟩
  · intro i
    exact fun h => distinct i (mem_singleton.mp h)
  · intro i
    exact fun h => separate i (mem_singleton.mp h)

end Four

end RankCompetition.TR05.Jet.Terminal
