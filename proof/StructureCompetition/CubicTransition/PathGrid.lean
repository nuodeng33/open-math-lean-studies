module

public import StructureCompetition.CubicMenus.Bottleneck
public import StructureCompetition.CubicTransition.EdgeProblem

/-! Exact equivalence of normalized cut paths and nonempty grid menus. -/
@[expose] public section

namespace StructureCompetition.CubicTransition

open Filter Topology Set Spacing CubicMenus
open scoped Matrix.Norms.L2Operator

variable {𝕜 : Type*} [RCLike 𝕜] {n N : ℕ} {a b t α c : ℝ}
variable {d k : ℕ → ℕ} {height scale : ℕ → ℝ} {M : Menu} {P : CutPath n}

noncomputable def position (p : Fin (n+1)) : ℝ := (p.val:ℝ)/n

lemma position_mono (hn : 0 < n) : StrictMono (position (n := n)) := by
  intro p q hpq
  exact div_lt_div_of_pos_right (Nat.cast_lt.mpr hpq) (by positivity)

lemma position_mem (p : Fin (n+1)) : position p ∈ integerGrid n :=
  mem_integerGrid.mpr ⟨_,Nat.le_of_lt_succ p.isLt,rfl⟩

/-- Only the specified r+2 nodes are relevant. -/
noncomputable def pathNode (P : CutPath n) (i : ℕ) : ℝ :=
  if i = 0 then 0 else if h : i ≤ P.length then
    position (P.node ⟨i-1,by have := P.pos; omega⟩) else 1

lemma pathNode_first (P : CutPath n) : pathNode P 0 = 0 := by
  simp [pathNode]

lemma pathNode_last (P : CutPath n) : pathNode P (P.length+1) = 1 := by
  simp [pathNode]

lemma pathNode_middle (P : CutPath n) (i : Fin P.length) :
    pathNode P (i.val+1) = position (P.node i) := by
  simp only [pathNode,Nat.succ_ne_zero,↓reduceIte,dite_eq_left (show i.val+1 ≤ P.length
    from i.isLt),Nat.add_sub_cancel,Fin.eta]

lemma pathNode_grid (hn : 0 < n) (P : CutPath n) (i : ℕ) :
    pathNode P i ∈ integerGrid n := by
  unfold pathNode
  split_ifs
  · exact (integerGrid_walls hn).1
  · exact position_mem _
  · exact (integerGrid_walls hn).2

lemma pathNode_strict (hn : 0 < n) (P : CutPath n) (i : ℕ) (hi : 0 < i) (hi' : i < P.length) :
    pathNode P i < pathNode P (i+1) := by
  let u : Fin P.length := ⟨i-1,by omega⟩
  let v : Fin P.length := ⟨i,hi'⟩
  have h := pathNode_middle P u
  rw [show u.val+1 = i by unfold u; dsimp; omega] at h
  rw [h,show pathNode P (i+1) = _ from pathNode_middle P v]
  exact position_mono hn (P.node.strictMono (show u < v from Fin.mk_lt_mk.mpr (show i-1 < i by omega)))

noncomputable def gridMenu (hn : 0 < n) (P : CutPath n) : Menu where
  r := P.length
  node := pathNode P
  left := pathNode_first P
  right := pathNode_last P
  ordered i hi := by
    by_cases h : i = 0
    · subst i
      rw [pathNode_first]
      exact (integerGrid_bounds hn (pathNode_grid hn P 1)).1
    rcases hi.eq_or_lt with h'|h'
    · subst i
      rw [pathNode_last]
      exact (integerGrid_bounds hn (pathNode_grid hn P _)).2
    · exact (pathNode_strict hn P i (by omega) h').le
  strict := pathNode_strict hn P

def Tracks (M : Menu) (P : CutPath n) : Prop :=
  M.r = P.length ∧ ∀ i : Fin P.length, M.node (i.val+1) = position (P.node i)

lemma gridMenu_tracks (hn : 0 < n) (P : CutPath n) : Tracks (gridMenu hn P) P :=
  ⟨rfl,pathNode_middle P⟩

lemma gridMenu_valid (hn : 0 < d N) {P : CutPath (d N)} (h : P.length ≤ k N) :
    (edgeProblem d k height scale t).Valid N (gridMenu hn P) :=
  ⟨P.pos,h,fun i _ => pathNode_grid hn P i⟩

theorem path_of_valid (hd : 0 < d N) (h : (edgeProblem d k height scale t).Valid N M) :
    ∃ P : CutPath (d N), P.length ≤ k N ∧ Tracks M P := by
  let f := fun i : Fin M.r => index (d N) (M.node (i.val+1))
  have hf : StrictMono f := by
    intro i j hij
    exact index_lt_index hd (h.2.2 _ (by omega)) (h.2.2 _ (by omega))
      (M.strict_between (i := i.val+1) (j := j.val+1) (by omega) (by omega) j.isLt)
  refine ⟨⟨M.r,h.1,OrderEmbedding.ofStrictMono f hf⟩,h.2.1,rfl,?_⟩
  intro i
  change M.node (i.val+1) = ((index (d N) (M.node (i.val+1))).val:ℝ)/(d N)
  exact (ratio_index hd (h.2.2 _ (Nat.succ_le_succ i.isLt.le))).symm

noncomputable def rawEdge (n : ℕ) (b t : ℝ) (M : Menu) (i : ℕ) : ℝ :=
  edgeValue b t (role M.r i) (index n (M.node i)) (index n (M.node (i+1)))

lemma index_step (hn : 0 < n) (h : Tracks M P) (i : Fin P.length) :
    index n (M.node (i.val+1)) = P.node i := by
  rw [h.2 i]
  exact index_ratio hn _

lemma left_edge (hn : 0 < n) (h : Tracks M P) :
    rawEdge n b t M 0 = endValue b t (reflectCut P.first) := by
  have he := index_step hn h ⟨0,P.pos⟩
  change index n (M.node (0+1)) = P.first at he
  rw [rawEdge,he]
  rfl

lemma right_edge (hn : 0 < n) (h : Tracks M P) :
    rawEdge n b t M M.r = endValue b t P.last := by
  have hp := P.pos
  have hr := h.1
  have he := index_step hn h ⟨P.length-1,by omega⟩
  change index n (M.node (P.length-1+1)) = P.last at he
  rw [show P.length-1+1 = M.r by omega] at he
  simp [rawEdge,he,edgeValue,role,show M.r ≠ 0 by omega]

lemma middle_edge (hn : 0 < n) (h : Tracks M P) (i j : Fin P.length)
    (he : i.val+1 = j.val) :
    rawEdge n b t M j.val = gapValue b t (P.node i) (P.node j) := by
  have hp := h.1
  have hi := index_step hn h i
  rw [he] at hi
  simp [rawEdge,hi,index_step hn h j,edgeValue,role,
    show j.val ≠ 0 by omega,show j.val ≠ M.r by omega]

theorem pathCosts_iff (hn : 0 < n) (h : Tracks M P) (c : ℝ) :
    c ∈ P.pathCosts b t ↔ ∃ i ≤ M.r, c = rawEdge n b t M i := by
  have hr := h.1
  constructor
  · rintro (rfl|rfl|⟨i,j,he,rfl⟩)
    · exact ⟨0,Nat.zero_le _,(left_edge hn h).symm⟩
    · exact ⟨M.r,le_rfl,(right_edge hn h).symm⟩
    · exact ⟨j.val,by omega,(middle_edge hn h i j he).symm⟩
  · rintro ⟨i,hi,rfl⟩
    by_cases hz : i = 0
    · exact Or.inl (hz ▸ left_edge hn h)
    rcases hi.eq_or_lt with h'|h'
    · subst i
      exact Or.inr (Or.inl (right_edge hn h))
    let l : Fin P.length := ⟨i-1,by omega⟩
    let r : Fin P.length := ⟨i,by omega⟩
    have hs : l.val+1 = r.val := by simp only [l,r]; omega
    exact Or.inr (Or.inr ⟨l,r,hs,middle_edge hn h l r hs⟩)

end StructureCompetition.CubicTransition
