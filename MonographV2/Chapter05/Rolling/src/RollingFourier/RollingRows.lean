module
public import RollingFourier.PreparationEndpoint
public import RollingFourier.ChargeSums
public import RollingFourier.RejectionEstimate
public import RollingFourier.FrequencyCosts
public import Mathlib.Data.List.OfFn

@[expose] public section
namespace MultiplicationBudget.RollingFourier
open Finset
noncomputable section

structure PriceRow where
  exponent : ℕ
  eps : ℝ
  rel : ℝ
  err : ℝ

def RetainedLevel.row {M : Law} (r : RetainedLevel M) (h : ℕ) : PriceRow :=
  ⟨2*h,r.eps,r.δ/r.s,r.error h⟩

def RollingTree.rows : {p : Law} → RollingTree p → ℕ → List PriceRow
  | _,.leaf _,_ => []
  | _,.sum prev next,h => next.row h :: prev.rows (2*h)
  | _,.merge left right next,h => next.row h :: (left.rows h ++ right.rows h)

lemma RollingTree.rows_price {p : Law} (tree : RollingTree p) (h : ℕ) :
    tree.linearPrice h = ((tree.rows h).map (fun r => (r.exponent:ℝ)*(r.eps+r.rel))).sum := by
  induction tree generalizing h with
  | leaf p => simp [RollingTree.linearPrice,RollingTree.rows]
  | sum prev next ih => simp [RollingTree.linearPrice,RollingTree.rows,RetainedLevel.row,ih]
  | merge left right next ihl ihr => simp [RollingTree.linearPrice,RollingTree.rows,RetainedLevel.row,ihl,ihr,List.sum_append]

lemma RollingTree.rows_error {p : Law} (tree : RollingTree p) (h : ℕ) :
    tree.error h = ((tree.rows h).map PriceRow.err).sum := by
  induction tree generalizing h with
  | leaf p => simp [RollingTree.error,RollingTree.rows]
  | sum prev next ih => simp [RollingTree.error,RollingTree.rows,RetainedLevel.row,ih]
  | merge left right next ihl ihr => simp [RollingTree.error,RollingTree.rows,RetainedLevel.row,ihl,ihr,List.sum_append]

lemma list_sum_rows {X : Type} (l : List X) (f : X→ℝ) :
    (l.map f).sum = ∑ i : Fin l.length, f l[i.val] := by
  rw [← List.ofFn_getElem_eq_map, List.sum_ofFn]

/-- Tagged actual same-law sum levels: j is the original level index,
not the traversal position. -/
def SumTrace.taggedRows {p : Law} : {d : ℕ} → {q : Law} → SumTrace p d q → ℕ → List (ℕ×PriceRow)
  | _,_,.zero,_ => []
  | d+1,_,.next prev step,h => (d+1,step.row h) :: prev.taggedRows (2*h)

lemma SumTrace.tagged_rows {p q : Law} {d : ℕ} (s : SumTrace p d q) (h : ℕ) :
    (s.taggedRows h).map Prod.snd = s.tree.rows h := by
  induction s generalizing h with
  | zero => rfl
  | next prev step ih => simp [SumTrace.taggedRows,SumTrace.tree,RollingTree.rows,ih]

lemma SumTrace.tagged_exponent {p q : Law} {d : ℕ} (s : SumTrace p d q) (h : ℕ)
    (j : ℕ) (r : PriceRow) (hm : (j,r)∈s.taggedRows h) :
    1≤j ∧ j≤d ∧ r.exponent=2*h*2^(d-j) := by
  induction s generalizing h with
  | zero => simp [SumTrace.taggedRows] at hm
  | @next d q prev step ih =>
    simp only [SumTrace.taggedRows,List.mem_cons,Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩|hm
    · simp [RetainedLevel.row]
    · obtain ⟨ha,hb,hc⟩ := ih (2*h) hm
      refine ⟨ha,by omega,?_⟩
      rw [hc,show d+1-j=(d-j)+1 by omega,pow_succ]
      ring

structure TaggedRow where
  prep : ℕ
  level : ℕ
  data : PriceRow

def PreparationTrace.taggedRows {P : ℕ→Law} {d : ℕ→ℕ} :
    {g : ℕ} → {p : Law} → PreparationTrace P d g p → ℕ → List TaggedRow
  | _,_,.first cur,h => (cur.taggedRows h).map (fun z => ⟨1,z.1,z.2⟩)
  | i+1,_,.next prev now merge,h =>
    ⟨i+1,d (i+1)+1,merge.row h⟩ :: ((now.taggedRows h).map (fun z => ⟨i+1,z.1,z.2⟩) ++ prev.taggedRows h)

lemma PreparationTrace.tagged_rows {P : ℕ→Law} {d : ℕ→ℕ} {g : ℕ} {p : Law}
    (s : PreparationTrace P d g p) (h : ℕ) : (s.taggedRows h).map TaggedRow.data = s.tree.rows h := by
  induction s with
  | first cur => simpa [PreparationTrace.taggedRows,PreparationTrace.tree,List.map_map,Function.comp_def] using cur.tagged_rows h
  | next prev now merge ih =>
    simp [PreparationTrace.taggedRows,PreparationTrace.tree,RollingTree.rows,List.map_map,Function.comp_def,now.tagged_rows h,ih]
lemma PreparationTrace.tagged_exponent {P : ℕ→Law} {d : ℕ→ℕ} {g : ℕ} {p : Law}
    (s : PreparationTrace P d g p) (h : ℕ) (r : TaggedRow) (hr : r∈s.taggedRows h) :
    1≤r.prep ∧ r.prep≤g ∧ 1≤r.level ∧ r.level≤d r.prep+1 ∧
      r.data.exponent*2^r.level≤(2*h)*2^(d r.prep+1) := by
  induction s with
  | first cur =>
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hr
    obtain ⟨h1,h2,h3⟩ := cur.tagged_exponent h z.1 z.2 (by simpa using hz)
    refine ⟨by simp,by simp,h1,by dsimp; omega,?_⟩
    change z.2.exponent*2^z.1≤(2*h)*2^(d 1+1)
    rw [h3,mul_assoc,← pow_add,Nat.sub_add_cancel h2,pow_succ]
    exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by decide))
  | @next i old cur prev now merge ih =>
    simp only [PreparationTrace.taggedRows,List.mem_cons,List.mem_append] at hr
    rcases hr with rfl | hcur | hprev
    · simp [RetainedLevel.row]
    · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hcur
      obtain ⟨h1,h2,h3⟩ := now.tagged_exponent h z.1 z.2 (by simpa using hz)
      refine ⟨by simp,by simp,h1,by dsimp; omega,?_⟩
      change z.2.exponent*2^z.1≤(2*h)*2^(d (i+1)+1)
      rw [h3,mul_assoc,← pow_add,Nat.sub_add_cancel h2,pow_succ]
      exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by decide))
    · obtain ⟨h1,h2,h3,h4,h5⟩ := ih hprev
      exact ⟨h1,by omega,h3,h4,h5⟩

lemma RetainedLevel.row_frequency {M : Law} (r : RetainedLevel M) (h : ℕ) (n : ℝ)
    (hn : 256≤n) (hh : 96≤2*h) (hδ : r.δ=n^(-9/20:ℝ))
    (hs : r.s=n^(-1/4:ℝ)) (hη : r.η≤n^(-12:ℝ)) :
    (r.row h).rel=n^(-1/5:ℝ) ∧ (r.row h).err≤2*n^(-12:ℝ) := by
  unfold RetainedLevel.row RetainedLevel.error
  constructor
  · change r.δ/r.s=n^(-1/5:ℝ)
    rw [hδ,hs]
    exact frequency_relative_loss n (by linarith)
  · change (r.s+r.δ)^(2*h)+r.η≤2*n^(-12:ℝ)
    rw [hδ,hs]
    linarith [small_frequency_cost n hn (2*h) hh]

theorem RollingTree.error_bound {p : Law} (tree : RollingTree p) (h : ℕ) (n : ℝ) (hn : 0<n)
    (hm : ((tree.rows h).length:ℝ)≤n^4/2)
    (hrow : ∀ r∈tree.rows h, r.err≤2*n^(-12:ℝ)) : tree.error h≤n^(-8:ℝ) := by
  rw [tree.rows_error,list_sum_rows]
  have H : (∑ i : Fin (tree.rows h).length, ((tree.rows h)[i.val]).err)≤
      ∑ _ : Fin (tree.rows h).length, 2*n^(-12:ℝ) := by
    apply sum_le_sum
    intro i _
    exact hrow _ (List.getElem_mem _)
  refine H.trans ?_
  simpa using total_frequency_error n hn (tree.rows h).length hm

/-- The finite exact price linearization, with the two contributions separated. -/
lemma RollingTree.linearPrice_rows {p : Law} (tree : RollingTree p) (h : ℕ) :
    tree.linearPrice h = (∑ i : Fin (tree.rows h).length, (((tree.rows h)[i.val]).exponent:ℝ)*((tree.rows h)[i.val]).eps) +
      ∑ i : Fin (tree.rows h).length, (((tree.rows h)[i.val]).exponent:ℝ)*((tree.rows h)[i.val]).rel := by
  rw [tree.rows_price,list_sum_rows]
  simp_rw [mul_add,sum_add_distrib]
end
end MultiplicationBudget.RollingFourier
