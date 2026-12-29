import TurnsPhase

namespace GridTurns

variable {k : ℕ}


variable {M : Type*} [AddCommGroup M]

/-- The input records the product ratio on the slice selected by the two
    endpoint lifts. 'rescale n' plays the role of the positive real factor.
    The geometric derivation of the product ratio is external. -/
structure Products (x : Vertex k) (t : Bool) (u : Route k → M)
    (rescale : ℤ → M → M) : Prop where
  zero_scale : ∀ v, rescale 0 v = v
  returns : ∀ a w, x.mark = t → u (a,a,w) = u (a,a,!w)
  disjoint : ∀ a w, x.mark ≠ t → u (a,a,w) = 0
  ratio : ∀ p, p.1 ≠ p.2.1 → ∃ r r' s s' n : ℤ,
    let z := x.mark
    let w := p.2.2
    let v := val z - val t
    let a := crossReal (val z) (val t) (val w) (val (other z t w)) r r' s s' v
    (n = v ∨ n = -v) ∧
        u (mate z t p) = rescale a (signed (parity n) (u p))

variable {x y : Vertex k} {t : Bool} {u : Route k → M} {f : ℤ → M → M}

theorem phase_input (h : Products x t u f) : Geometric x t u := by
  refine ⟨h.returns,h.disjoint,?_⟩
  intro p hp
  obtain ⟨r,r',s,s',n,h0⟩ := h.ratio p (different_rows.mp hp)
  dsimp only at h0
  have ht := (both_cuts (val x.mark) (val t) (val p.2.2)
    (val (other x.mark t p.2.2)) r r' s s').1
  have he : parity n = (x.mark ^^ t) := by
    apply phase_parity
    rcases h0.1 with hg|hg
    · exact Or.inl hg
    · exact Or.inr (by rw [hg,neg_sub])
  rw [h0.2,ht,h.zero_scale,he]

theorem rank_formula (k : ℕ) :
    3 * Fintype.card (Vertex k) + 12 * Fintype.card (Vertex k) = 15 * 2^(2*k+1) := by
  rw [tag_count,← Nat.add_mul]

theorem ranks :
    3 * Fintype.card (Vertex 1) + 12 * Fintype.card (Vertex 1) = 120 ∧
    3 * Fintype.card (Vertex 254) + 12 * Fintype.card (Vertex 254) = 15 * 2^509 := by
  rw [rank_formula,rank_formula]
  exact ⟨by decide, congrArg (fun n : ℕ => 15 * 2^n) (show (2:ℕ)*254+1=509 by decide)⟩

theorem all_edges (x : Vertex k) : ∀ a w, Adjacent (step x a w) x ∧
    x = step (step x a w) a x.mark :=
  fun a w => ⟨adjacent_symm (edge x a w),(step_back x a w).symm⟩

variable [DecidableEq (Vertex k)]

theorem two_directions (hu : Products x y.mark u f) :
    ∀ side, ∑ p, term side x y u p = 0 :=
  fun side => all_paths_zero side (phase_input hu)

theorem complete (hu : Products x y.mark u f) (L R : Vertex k → Prop)
    (hLR : ∀ i j, Adjacent i j → (L i ↔ R j)) :
    (∀ side, ∑ p, term side x y u p = 0) ∧
    (((∀ i, ¬ L i) ∧ (∀ j, ¬ R j)) ∨ ((∀ i, L i) ∧ (∀ j, R j))) ∧
    3 * Fintype.card (Vertex k) + 12 * Fintype.card (Vertex k) = 15 * 2^(2*k+1) :=
  ⟨two_directions hu,connected hLR,rank_formula k⟩

end GridTurns
