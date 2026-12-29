import TurnsDiamond

namespace GridTurns

variable {k : ℕ}


variable {M : Type*} [AddCommGroup M]

def signed (b : Bool) (x : M) : M := if b then -x else x

/-- Label of the only arrow on this two-step path to which a sign is attached. -/
def exponent (side z t w : Bool) : Bool := (if side then t else z) ^^ w

theorem sign_pair (side z t w : Bool) (a : M) :
    signed (exponent side z t w) a +
      signed (exponent side z t (other z t w)) (signed (z ^^ t) a) = 0 := by
  cases side <;> cases z <;> cases t <;> cases w <;> simp [signed,exponent,other]

/-- The three local geometric inputs. The labels of the endpoint
    and its row are computed by the graph, not provided separately. -/
structure Geometric (x : Vertex k) (t : Bool) (u : Route k → M) : Prop where
  same : ∀ a w, x.mark = t → u (a,a,w) = u (a,a,!w)
  disjoint : ∀ a w, x.mark ≠ t → u (a,a,w) = 0
  phase : ∀ p, (finish x t p).row ≠ x.row →
      u (mate x.mark t p) = signed (x.mark ^^ t) (u p)

variable {x : Vertex k} {t : Bool} {u : Route k → M}

theorem geo_pair (h : Geometric x t u) (p : Route k) :
    u (mate x.mark t p) = signed (x.mark ^^ t) (u p) := by
  rcases p with ⟨a,b,w⟩
  by_cases ha : a = b
  · subst b
    by_cases hz : x.mark = t
    · have hr : ∀ a b, other a a b = (!b) := by decide
      rw [h.same a w hz]
      simp [mate,hz,hr,signed]
    · simp [mate,h.disjoint a _ hz,signed]
  · exact h.phase _ (different_rows.mpr ha)

def term (side : Bool) (x y : Vertex k) [DecidableEq (Vertex k)]
    (u : Route k → M) (p : Route k) : M :=
  if finish x y.mark p = y then signed (exponent side x.mark y.mark p.2.2) (u p) else 0

variable [DecidableEq (Vertex k)] {y : Vertex k}

theorem paired_zero (side : Bool) (h : Geometric x y.mark u) (p : Route k) :
    term side x y u p + term side x y u (mate x.mark y.mark p) = 0 := by
  unfold term
  rw [same_target,geo_pair h p]
  split
  · exact sign_pair side x.mark y.mark p.2.2 (u p)
  · exact zero_add 0

theorem mate_distinct (side : Bool) (h : Geometric x y.mark u) (p : Route k)
    (hne : term side x y u p ≠ 0) : mate x.mark y.mark p ≠ p := by
  intro he
  have ha : p.2.1 = p.1 := congrArg Prod.fst he
  have hm : other x.mark y.mark p.2.2 = p.2.2 :=
    congrArg (fun q : Route k => q.2.2) he
  by_cases ht : x.mark = y.mark
  · rw [ht] at hm
    exact flip_ne _ _ hm
  · apply hne
    have hz : u p = 0 := by
      obtain ⟨a,b,w⟩ := p
      change b = a at ha
      subst b
      exact h.disjoint a w ht
    simp [term,hz,signed]

theorem all_paths_zero (side : Bool) (h : Geometric x y.mark u) :
    ∑ p, term side x y u p = 0 := by
  exact Finset.sum_involution (fun p _ => mate x.mark y.mark p)
    (fun p _ => paired_zero side h p) (fun p _ => mate_distinct side h p)
    (fun _ _ => Finset.mem_univ _) (fun p _ => undo _ _ p)

end GridTurns
