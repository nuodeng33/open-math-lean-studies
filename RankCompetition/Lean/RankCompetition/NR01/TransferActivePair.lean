module

public import RankCompetition.NR01.TransferPairZero
public import RankCompetition.NR01.TransferLongCount

/-! Every simple vertex on the unit circle has a pair of active
directions with negative interaction inside the live set of any
high-density configuration of size greater than four. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.NR01.Transfer

open RankCompetition.NR01.Odd Odd.Slice Quadratic SpanCuts

variable {n r : ℕ} [NeZero n] {p : Pair n r} {x : LiftVertices p}
  {e : Fin n → LiftVertices p} {W : Finset (Fin n)}

def supportUnion (p : Pair n r) (e : Fin n → LiftVertices p) (W : Finset (Fin n)) :=
  labels (fun j => (e j).val) W

namespace LocalRays

variable (R : LocalRays p x)

def matrix := interaction (fun i => R.a i / R.scale i) (fun i => R.b i / R.scale i)
  R.massRow

lemma represents (h : Visible p e) (hx : deficit p x = 0) :
    Reproduces (fun j => (e j).val) R.matrix := by
  refine reproduce h hx _ _ _ ?_ ?_ R.mass_one
  · intro y
    rw [← R.sum_a y]
    exact sum_congr rfl fun _ _ => by unfold weight;ring
  intro y
  rw [← R.sum_b y]
  exact sum_congr rfl fun _ _ => by unfold weight;ring

lemma active_pair (hn : 3 ≤ n) (h : Visible p e)
    (hd : DenseSubset (fun j => (e j).val) W) (hw : W.card ≠ 4) (hx : deficit p x = 0) :
    ∃ i ∈ supportUnion p e W, ∃ j ∈ supportUnion p e W,
      x.val i = 0 ∧ x.val j = 0 ∧ R.drop i ≠ R.drop j ∧ R.cost i j < 0 := by
  obtain ⟨i,hi,j,hj,hn'⟩ := hd.negative hw (fun a k => (e a).property.1.2 k)
    (R.represents h hx)
  have ht : R.cost i j < 0 := lt_of_not_ge fun h₀ => hn'.not_ge (R.mass_bound hn hx h₀)
  have h₁ : x.val i = 0 := by
    by_contra e
    rw [R.cost_zero e] at ht
    exact lt_irrefl _ ht
  have h₂ : x.val j = 0 := by
    by_contra e
    rw [R.cost_symm,R.cost_zero e] at ht
    exact lt_irrefl _ ht
  exact ⟨i,hi,j,hj,h₁,h₂,fun he => ht.not_ge (R.equal_drop hn hx h₁ h₂ he),ht⟩

end LocalRays

def Stays (L : Finset (Fin r)) (x : LiftVertices p) :=
  ∀ i, i ∉ L → x.val i = 0

def LargeAt (p : Pair n r) (L : Finset (Fin r)) (x : LiftVertices p) :=
  ∃ i ∈ L, ∃ j ∈ L, i ≠ j ∧ x.val i = 0 ∧ x.val j = 0 ∧
    5 ≤ (faceVertices p x i j).card

lemma marked_stays {j} (hj : j ∈ W) : Stays (supportUnion p e W) (e j) :=
  fun _ hi => by_contra fun h => hi (live_of_mem hj h)

lemma stays_face {L : Finset (Fin r)} (hx : Stays L x) {i j : Fin r}
    (hi : i ∈ L) (hj : j ∈ L) {y} (hy : y ∈ faceVertices p x i j) : Stays L y := by
  intro k hk
  exact (mem_filter.mp hy).2 k (hx k hk) (fun e => hk (e.symm ▸ hi)) (fun e => hk (e.symm ▸ hj))

theorem SimpleLift.face_alternative (hs : SimpleLift p) (hn : 3 ≤ n) (h : Visible p e)
    (hd : DenseSubset (fun j => (e j).val) W) (hw : W.card ≠ 4)
    (hx : deficit p x = 0) (hc : Stays (supportUnion p e W) x) :
    LargeAt p (supportUnion p e W) x ∨
      ∃ y, Linked x y ∧ Stays (supportUnion p e W) y ∧ 0 < deficit p y := by
  obtain ⟨R⟩ := hs.rays hn x
  obtain ⟨i,hi,j,hj,hi',hj',hne,hcost⟩ := R.active_pair hn h hd hw hx
  have hm (k) (hk : k ∈ supportUnion p e W) (hk' : x.val k = 0)
      (hn' : deficit p (R.next k) ≠ 0) :
      ∃ y, Linked x y ∧ Stays (supportUnion p e W) y ∧ 0 < deficit p y := by
    refine ⟨R.next k,R.linked hk',?_,(deficit_nonneg hn _ _).lt_of_ne hn'.symm⟩
    exact fun l hl => R.keeps _ _ (hc l hl) (fun e => hl (e.symm ▸ hk))
  by_cases he : deficit p (R.next i) = 0
  · by_cases he' : deficit p (R.next j) = 0
    · have hij : i ≠ j := fun e => hne (congrArg _ e)
      have hf : ¬R.Fourth i j := fun hf => hcost.not_ge (R.fourth_cost hn hx hij he he' hf)
      exact Or.inl ⟨i,hi,j,hj,hij,hi',hj',R.big hs hn hi' hj' hne hf⟩
    exact Or.inr (hm j hj hj' he')
  exact Or.inr (hm i hi hi' he)

end RankCompetition.NR01.Transfer
