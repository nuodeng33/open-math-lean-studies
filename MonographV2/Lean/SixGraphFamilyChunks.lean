import SixGraphEmbedding
namespace ChapterSixVolume
noncomputable section

/-- The two original obligations at a graph index: topology in the
outer skeleton, and the checked mapping of the base DAG when its
fixed index range applies. No global dependent-array decision is needed. -/
def graphFamilyAt (g h:Array GraphOp) (f:ℕ→ℕ) (G i:ℕ):Prop :=
  (h.getD i (.input 0)).parentsBefore i ∧
    (i<G→graphEmbedsAt h f i (g.getD i (.input 0)))

instance (g h:Array GraphOp)(f:ℕ→ℕ)(G i:ℕ):Decidable (graphFamilyAt g h f G i):=by
  unfold graphFamilyAt
  infer_instance

def GraphFamilyBefore (g h:Array GraphOp)(f:ℕ→ℕ)(G n:ℕ):Prop :=
  ∀ i,i<n→graphFamilyAt g h f G i

def GraphFamilySlice (g h:Array GraphOp)(f:ℕ→ℕ)(G start count:ℕ):Prop :=
  ∀ j:Fin count,graphFamilyAt g h f G (start+j.val)

instance (g h:Array GraphOp)(f:ℕ→ℕ)(G start count:ℕ):
    Decidable (GraphFamilySlice g h f G start count):=by
  unfold GraphFamilySlice
  infer_instance

theorem graphFamilyBefore_zero (g h:Array GraphOp)(f:ℕ→ℕ)(G:ℕ):
    GraphFamilyBefore g h f G 0:=by
  intro i hi
  exact False.elim (Nat.not_lt_zero i hi)

theorem graphFamilyBefore_extend {g h:Array GraphOp}{f:ℕ→ℕ}{G n m:ℕ}
    (hb:GraphFamilyBefore g h f G n)(hs:GraphFamilySlice g h f G n m):
    GraphFamilyBefore g h f G (n+m):=by
  intro i hi
  by_cases hin:i<n
  · exact hb i hin
  · let j:Fin m:=⟨i-n,by omega⟩
    have hidx:n+j.val=i:=by dsimp [j];omega
    simpa only [hidx] using hs j

theorem graphFamilyBefore_topological {g h:Array GraphOp}{f:ℕ→ℕ}{G n:ℕ}
    (hsize:h.size=n)(hb:GraphFamilyBefore g h f G n):
    GraphTopological h:=by
  intro i
  have hi:i.val<n:=hsize ▸ i.isLt
  have hh:=(hb i.val hi).1
  change (h.getD i.val (.input 0)).parentsBefore i.val at hh
  rw [Array.getD_eq_getD_getElem?,Array.getElem?_eq_getElem i.isLt] at hh
  exact hh

theorem graphFamilyBefore_embedding {g h:Array GraphOp}{f:ℕ→ℕ}{G n:ℕ}
    (hgsize:g.size=G)(hn:G≤n)(hb:GraphFamilyBefore g h f G n):
    GraphEmbedding g h f:=by
  intro i
  have hi:i.val<G:=hgsize ▸ i.isLt
  have hh:=(hb i.val (lt_of_lt_of_le hi hn)).2 hi
  change graphEmbedsAt h f i.val (g.getD i.val (.input 0)) at hh
  rw [Array.getD_eq_getD_getElem?,Array.getElem?_eq_getElem i.isLt] at hh
  exact hh

#print axioms graphFamilyBefore_extend
#print axioms graphFamilyBefore_topological
#print axioms graphFamilyBefore_embedding
end
end ChapterSixVolume
