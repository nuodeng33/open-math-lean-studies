module

public import StructureCompetition.CubicMenus.Search

@[expose] public section

namespace StructureCompetition.CubicMenus

variable {𝕜 : Type*} [RCLike 𝕜] {O : MassOracle} {n p q k l h d : ℕ} {b t w : ℝ}

/-- Reverse chronological storage lets a successful jump prepend a
position without traversing an existing list. -/
structure Scan where
  start : ℕ
  here : ℕ
  rev : List ℕ
  calls : ℕ
  deriving Repr

def runBy (O : MassOracle) (n : ℕ) : ℕ → Scan
  | 0 =>
    let s := startBy O n
    ⟨s.1,s.1,[s.1],s.2⟩
  | k+1 =>
    let r := runBy O n k
    if n-r.start ≤ r.here then r
    else
      let q := jumpBy O n r.here
      ⟨r.start,q.1,q.1::r.rev,r.calls+q.2⟩

/-- A positive-budget, positive-tolerance decision. None means the
limit would be exceeded. Some returns actual counts, in order. -/
def solveBy (O : MassOracle) (n j : ℕ) : Option (List ℕ) :=
  if j = 0 then none
  else
    let r := runBy O n (j-1)
    if n-r.start ≤ r.here then some r.rev.reverse else none

noncomputable def cutList (n : ℕ) (b t w : ℝ) (k : ℕ) : List ℕ :=
  (List.range (k+1)).map fun i => (greedyCut n b t w i).val

lemma cutList_step (n k : ℕ) (b t w : ℝ) :
    cutList n b t w (k+1) = cutList n b t w k ++ [(greedyCut n b t w (k+1)).val] := by
  unfold cutList
  rw [List.range_succ,List.map_append,List.map_singleton]

theorem runBy_correct (ho : OracleCorrect O b t w) (hb : 0 < b) (ht : 1 ≤ t)
    (hw : 0 < w) (n k : ℕ) :
    let r := runBy O n k
    let i := min k (stopIndex n b t w)
    r.start = (startCut n b t w).val ∧ r.here = (greedyCut n b t w i).val ∧
    r.rev.reverse = cutList n b t w i ∧ r.calls ≤ (i+1)*searchBound n := by
  induction k with
  | zero =>
    obtain ⟨hs,hc⟩ := startBy_correct ho hb ht hw n
    simpa [runBy,cutList,greedyCut,hs] using hc
  | succ k ih =>
    let r := runBy O n k
    obtain ⟨hs,hh,hr,hc⟩ := ih
    have he : n-r.start ≤ r.here ↔ stopIndex n b t w ≤ k := by
      change n-(runBy O n k).start ≤ (runBy O n k).here ↔ _
      rw [hs,hh,← stopIndex_le_iff]
      omega
    rw [runBy]
    dsimp only
    split
    next h =>
      have hk := he.mp h
      rw [min_eq_right (by omega : stopIndex n b t w ≤ k+1)]
      rw [min_eq_right hk] at hh hr hc
      exact ⟨hs,hh,hr,hc⟩
    next h =>
      have hk : k < stopIndex n b t w := lt_of_not_ge fun h' => h (he.mpr h')
      rw [min_eq_left hk.le] at hh hr hc
      rw [min_eq_left hk]
      have hlt : (greedyCut n b t w k).val < n := by
        have hn := (stopIndex_le_iff n b t w k).not.mp hk.not_ge
        omega
      obtain ⟨hj,hcost⟩ := jumpBy_correct ho hb ht hw _ hlt
      rw [hh,hj,List.reverse_cons,hr,cutList_step,show greedyCut n b t w (k+1) = jump b t w (greedyCut n b t w k) from by rw [greedyCut]]
      refine ⟨hs,rfl,rfl,?_⟩
      rw [Nat.succ_mul (k+1)]
      exact Nat.add_le_add hc hcost

theorem solveBy_spec (ho : OracleCorrect O b t w) (hb : 0 < b) (ht : 1 ≤ t)
    (hw : 0 < w) (n k : ℕ) :
    solveBy O n (k+1) =
      if stopIndex n b t w ≤ k then some (cutList n b t w (stopIndex n b t w)) else none := by
  obtain ⟨hs,hh,hr,_⟩ := runBy_correct ho hb ht hw n k
  simp only [solveBy,Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel,hs,hh,hr,← stopIndex_le_iff]
  by_cases hk : stopIndex n b t w ≤ k
  · simp [hk]
  · simp [hk,min_eq_left (le_of_not_ge hk)]

theorem cutList_finset (n k : ℕ) (b t w : ℝ) :
    (cutList n b t w k).toFinset = (chosen n b t w (k+1)).image Fin.val := by
  ext x
  simp [cutList,chosen,Finset.image_image,Function.comp_def]

theorem solveBy_correct (ht : 1 ≤ t) {a : ℝ} (ha : 0 < a) (ho : OracleCorrect O (2*a^3) t w)
    (hw : 0 < w) (hn : 0 < n)
    {K : Set (Schatten 𝕜 n ht)} (hK : IsCompact K)
    (hSK : Metric.sphere 0 1 ⊆ K) (hKB : K ⊆ Metric.closedBall 0 1) (k : ℕ) :
    ((solveBy O n (k+1)).isSome = true ↔ W_R (cubic ht a) K (k+1) ≤ w) ∧
    (∀ L, solveBy O n (k+1) = some L →
      L.toFinset = (shortest n (2*a^3) t w).image Fin.val ∧
      L.length = (shortest n (2*a^3) t w).card) ∧
    (runBy O n k).calls ≤ (k+1) * searchBound n := by
  have hb : 0 < 2*a^3 := by positivity
  rw [solveBy_spec ho hb ht hw, cubic_greedy_iff ht ha hw hn hK hSK hKB,← stopIndex_le_iff]
  refine ⟨?_,?_,(runBy_correct ho hb ht hw n k).2.2.2.trans
    (Nat.mul_le_mul_right _ (Nat.succ_le_succ (min_le_left _ _)))⟩
  · split <;> simp_all
  · intro L h
    split at h
    · obtain rfl := Option.some.inj h
      rw [(shortest_isLeast hb.le hw n t).2.2.1]
      exact ⟨cutList_finset _ _ _ _ _,by simp [cutList]⟩
    · contradiction

end StructureCompetition.CubicMenus
