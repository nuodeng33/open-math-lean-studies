import KSFullTagIncidence

namespace KSTag
open KSSeed KSOuter KSTorus
open scoped Matrix Manifold ContDiff
noncomputable section

abbrev Selection := (p : KSGrid.Node) → actual p → Bool

def graded (f : Selection) : KSGrid.Selection := fun p r => f p (index p r)

def closed (f : Selection) : Prop :=
  ∀ p q, KSGrid.Arrow p q → ∀ u : actual p, ∀ v : actual q,
    (u.val ∩ v.val).Nonempty → f p u = true → f q v = true

def proper (f : Selection) : Prop :=
  (∃ p u, f p u = true) ∧ (∃ p u, f p u = false)

theorem actualClosed (f : Selection) : closed f ↔ KSGrid.respects (graded f) := by
  constructor
  · intro h
    exact ⟨fun j e r => h _ _ (.left e j) _ _ (meeting (.left e j) r),
      fun i e r => h _ _ (.right e i) _ _ (meeting (.right e i) r)⟩
  intro h p q a u v e
  obtain ⟨i,rfl⟩ := indexOnto p u
  obtain ⟨j,rfl⟩ := indexOnto q v
  obtain ⟨r,rfl,rfl⟩ := (incident a i j).mp e
  cases a with
  | left k n => exact h.1 n k r
  | right k n => exact h.2 n k r

theorem actualProper (f : Selection) : proper f ↔ KSGrid.proper (graded f) := by
  constructor
  · rintro ⟨⟨p,u,a⟩,⟨q,v,b⟩⟩
    obtain ⟨i,rfl⟩ := indexOnto p u
    obtain ⟨j,rfl⟩ := indexOnto q v
    exact ⟨⟨_,_,a⟩,⟨_,_,b⟩⟩
  rintro ⟨⟨p,u,a⟩,⟨q,v,b⟩⟩
  exact ⟨⟨p,index p u,a⟩,⟨q,index q v,b⟩⟩

noncomputable scoped instance actualFintype (p : KSGrid.Node) : Fintype (actual p) :=
  Fintype.ofEquiv _ (atlas p)

def sum (f : Selection) := ∑ i, ∑ j,
  ((NineTable.tangentSum i j:ℚ) / Nat.card (actual (i,j))) *
    (∑ u : actual (i,j), (KSGrid.bit (f (i,j) u):ℚ))

theorem transfer (f : Selection) : sum f = KSGrid.tilt (graded f) := by
  rw [sum,KSGrid.tilt]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [branchSize,Int.cast_sum]
  exact congrArg (fun z : ℚ => _ * z) (Fintype.sum_equiv (atlas (i,j)).symm _ _ (by
    intro x
    change _ = (KSGrid.bit (f _ (atlas _ ((atlas _).symm x))):ℚ)
    rw [Equiv.apply_symm_apply]))

theorem negative (f : Selection) (a : proper f) (c : closed f) : sum f < 0 := by
  rw [transfer]
  exact KSGrid.negative _ ((actualProper _).mp a) ((actualClosed _).mp c)

end
end KSTag