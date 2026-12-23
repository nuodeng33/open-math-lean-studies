module

public import StructureCompetition.ProjectionAxis.Pivot
public import StructureCompetition.ProjectionAxis.Gaps

/-! Every height of the closed prism is attained. Coincident labels receive both contributions. -/
@[expose] public section
namespace StructureCompetition.ProjectionAxis
open Triangulation Triangulation.Prism Intrinsic.Marked
open scoped Classical
noncomputable section

variable {V T : Type} [Fintype V] [Fintype T] {n : ℕ}

def splitWeight (h : Level V T n) (i j : Fin (n+1)) (p : ℕ) (s : ℝ)
    (x : V → ℝ) (u : V × T) :=
  (if u.2 = h.key i u.1 then (1-share p s u.1)*x u.1 else 0) +
    (if u.2 = h.key j u.1 then share p s u.1*x u.1 else 0)

variable (h : Level V T n) (i j : Fin (n+1)) (p : ℕ) (s : ℝ) (x : V → ℝ)

theorem split_base : base (splitWeight h i j p s x) = x := by
  funext v
  simp only [base,splitWeight,Finset.sum_add_distrib]
  simp
  ring

theorem split_total : total h (splitWeight h i j p s x) =
    ∑ v, ((1-share p s v)*x v*level h i v + share p s v*x v*level h j v) := by
  rw [total,weight,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro v _
  simp [splitWeight,level,add_mul,ite_mul,Finset.sum_add_distrib]

theorem split_normal (hs : s ∈ Set.Icc (0:ℝ) 1) (hx : normalized x) :
    normalized (splitWeight h i j p s x) := by
  refine ⟨?_,?_⟩
  · rintro ⟨v,t⟩
    have w := share_unit (p:=p) (v:=v) hs
    apply add_nonneg
    · split
      · exact mul_nonneg (sub_nonneg.mpr w.2) (hx.1 _)
      exact le_rfl
    split
    · exact mul_nonneg w.1 (hx.1 _)
    exact le_rfl
  rw [←base_sum,split_base]
  exact hx.2

omit [Fintype T] in
theorem split_cell : Cell h i j p (splitWeight h i j p s x) := by
  intro v t pos
  change 0 < (if t = h.key i v then (1-share p s v)*x v else 0) +
    (if t = h.key j v then share p s v*x v else 0) at pos
  rcases lt_trichotomy (label v) p with lt|eq|gt
  · right
    refine ⟨?_,lt.le⟩
    by_contra miss
    simp [share,lt,miss] at pos
  · by_cases a : t = h.key i v
    · exact Or.inl ⟨a,eq.ge⟩
    right
    refine ⟨?_,eq.le⟩
    by_contra miss
    simp [a,miss] at pos
  left
  refine ⟨?_,gt.le⟩
  by_contra miss
  simp [share,gt.not_gt,gt,miss] at pos

theorem neighboring {a : Fin (n+1) → ℝ} {t : ℝ}
    (lo : a 0 ≤ t) (hi : t ≤ a (Fin.last n)) :
    ∃ i j, Next i j ∧ a i ≤ t ∧ t ≤ a j := by
  rcases locate a t lo hi with ⟨k,eq⟩ | ⟨k,l,r⟩
  · exact ⟨k,k,⟨le_rfl,fun m => le_total m k⟩,eq.le,eq.ge⟩
  refine ⟨k.castSucc,k.succ,⟨Fin.castSucc_lt_succ.le,?_⟩,l.le,r.le⟩
  intro m
  rcases le_or_gt m k.castSucc with le|gt
  · exact Or.inl le
  exact Or.inr (show k.succ ≤ m from Nat.succ_le_of_lt (show k.val < m.val from gt))

theorem prism_cover {V T : Type} [Fintype V] [Fintype T] {n : ℕ} (h : Level V T n)
    {K : Set (V → ℝ)} (hn : ∀ x ∈ K, normalized x) (x : V → ℝ) (t : ℝ)
    (ht : (x,t) ∈ region K (floorAt h)) :
    ∃ z ∈ domain h K, base z = x ∧ total h z = t := by
  obtain ⟨hx,lo,hi⟩ := ht
  obtain ⟨a,b,next,l,r⟩ := neighboring (a:=fun k => floorAt h k x) lo hi
  obtain ⟨p,s,hs,eq⟩ := weighted_pivot x (level h a) (level h b) t l r
  have e := split_base h a b p s x
  exact ⟨_,⟨split_normal h a b p s x hs (hn x hx),e.symm ▸ hx,
    a,b,p,next,split_cell h a b p s x⟩,e,(split_total h a b p s x).trans eq⟩

end
end StructureCompetition.ProjectionAxis
