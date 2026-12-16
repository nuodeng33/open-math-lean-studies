import ParityHistSlice
/-! B.5: sparse encoding by two finite obstruction tests. -/
noncomputable section
namespace MAIS.CoinLine.Parity.History
open Set Metric Finset Filter
open scoped Classical Topology
variable {ι : Type} [Fintype ι] [Nonempty ι] {n k N : ℕ} {τ : Type} [Fintype τ] [Nonempty τ]
  {D : Dynamics ι} {P : Guard ι} {s : ℝ} {u : Row} {cut : τ → Row → Prop}

theorem Loop.allows {a : ι} (h : Loop D P s N u a) : P a u := by
  obtain ⟨n,hn,w,z,_,ht,rfl,_,rfl⟩ := h
  exact (ht.1.2 ⟨0,hn⟩).1

theorem prefer (hc : LoopClaim D P s N)
    (hd : ∀ v a a', P a v → P a' v → a≠a' → ∃ l, cut l v) :
    ∃ (p : Row → ι) (tag : Row → τ), ∀ v a, P a v → a ≠ p v →
      ¬ Loop D P s N v a ∧ cut (tag v) v := by
  have sel (v : Row) : ∃ a : ι, (∀ a', Loop D P s N v a' → a'=a) ∧
      ((∃ a', P a' v) → P a v) := by
    by_cases hl : ∃ a, Loop D P s N v a
    · obtain ⟨a,ha⟩ := hl
      exact ⟨a,fun a' ha' => hc v a' a ha' ha,fun _ => ha.allows⟩
    · have hh (a : ι) (ha : Loop D P s N v a) : False := hl ⟨a,ha⟩
      by_cases hp : ∃ a, P a v
      · exact ⟨hp.choose,fun a ha => (hh a ha).elim,fun _ => hp.choose_spec⟩
      · exact ⟨Classical.arbitrary _,fun a ha => (hh a ha).elim,fun h => (hp h).elim⟩
  choose p hp using sel
  have sel' (v : Row) : ∃ l, (∃ l, cut l v) → cut l v := by
    by_cases hc' : ∃ l, cut l v
    · exact ⟨hc'.choose,fun _ => hc'.choose_spec⟩
    · exact ⟨Classical.arbitrary _,fun h => (hc' h).elim⟩
  choose tag ht using sel'
  refine ⟨p,tag,fun v a ha h => ⟨fun hl => h ((hp v).1 a hl),?_⟩⟩
  exact ht v (hd v _ _ ha ((hp v).2 ⟨a,ha⟩) h)

theorem obstruction_keys (hl : LoopClaim D P s (k*N)) (hc : CutClaim D P s cut k)
    (hd : ∀ v a a', P a v → P a' v → a≠a' → ∃ l, cut l v)
    (hA : ∀ w∈pointWords D P (k*N) u, Arc D P s w (run D w u.1 u.2)) :
    Keyed D P u (Fintype.card (cutKeys ι τ k)) k N τ := by
  obtain ⟨p,tag,hp⟩ := prefer hl hd
  obtain ⟨T,hT,hbad⟩ := exceptional hc
  refine ⟨T,p,tag,hT,?_⟩
  intro w hw i j hij hi hj
  have h := hA w hw
  obtain ⟨hL,hi'⟩ := hp _ _ (h.1.2 i).1 hi
  have hj' := (hp _ _ (h.1.2 j).1 hj).2
  obtain ⟨m,hm,w',z',hm',hz,hs,he,hf⟩ := arc_sub h hij
  constructor
  · intro eq
    exact hL ⟨m,hm,w',z',by omega,hz,hs,he.trans eq.symm,hf⟩
  · intro hshort htag
    change tag (pointAt D u w i) = tag (pointAt D u w j) at htag
    change z' 0 = pointAt D u w i at hs
    change z' (Fin.last m) = pointAt D u w j at he
    have hb := hbad m hm (by omega) w' (tag (pointAt D u w i)) z' hz
      (by rw [hs]; exact hi') (by rw [he,htag]; exact hj')
    rwa [hs] at hb

#print axioms obstruction_keys

end MAIS.CoinLine.Parity.History
