/-! A pair of old endpoint labels. Works over any field. -/
namespace ArcPrym

variable {I E R : Type} [Lean.Grind.Field R]

def mulVec (a : R) (v : I → R) : I → R := fun i => a*v i

theorem ratio (v : I → R) (c a b : R)
    (hv : ∃ j, v j ≠ 0) (hc : c ≠ 0)
    (h : mulVec a (mulVec c v) = mulVec c (mulVec b v)) : a=b := by
  obtain ⟨j,hj⟩ := hv
  have g := congrFun h j
  simp only [mulVec] at g
  grind

theorem along_edge (D T : (I → R) → I → R)
    (v w : I → R) (c a b : R) (hv : ∃ j, v j ≠ 0)
    (hl : ∀ x s, D (mulVec s x)=mulVec s (D x))
    (ht : ∀ x s, T (mulVec s x)=mulVec s (T x))
    (comm : ∀ x, D (T x)=T (D x))
    (hvD : D v=mulVec b v) (hwD : D w=mulVec a w)
    (hc : c ≠ 0) (hw : T w=mulVec c v) :
    a=b := by
  have h := comm w
  rw [hwD,ht,hw,hl,hvD] at h
  exact ratio v c a b hv hc h.symm

omit [Lean.Grind.Field R] in
theorem two_colors (s t : E → R) (u v : E) (hd : t u ≠ t v)
    (h : ∀ i j, t i ≠ t j → s i=s j) : ∀ i, s i=s u := by
  intro i
  by_cases e : t i=t u
  · exact (h i v (by grind)).trans (h u v hd).symm
  · exact h i u e

theorem color_lines (D : (I → R) → I → R)
    (T : E → (I → R) → I → R) (w : E → I → R)
    (s t : E → R) (u v : E) (hd : t u ≠ t v)
    (hv : ∀ i, ∃ j, w i j ≠ 0)
    (hl : ∀ x a, D (mulVec a x)=mulVec a (D x))
    (ht : ∀ i x a, T i (mulVec a x)=mulVec a (T i x))
    (comm : ∀ i x, D (T i x)=T i (D x))
    (he : ∀ i, D (w i)=mulVec (s i) (w i))
    (ha : ∀ i j, t i ≠ t j → ∃ c, c ≠ 0 ∧ T j (w i)=mulVec c (w j)) :
    ∀ i, D (w i)=mulVec (s u) (w i) := by
  have hs : ∀ i j, t i ≠ t j → s i=s j := by
    intro i j h
    obtain ⟨c,hc,hj⟩ := ha i j h
    exact along_edge D (T j) (w j) (w i) c (s i) (s j) (hv j)
        hl (ht j) (comm j) (he j) (he i) hc hj
  intro i
  rw [he, two_colors s t u v hd hs i]

omit [Lean.Grind.Field R] in
theorem two_families (a : I → R) (b : E → R) (u : I) (v : E)
    (h : ∀ i e, a i=b e) : (∀ i, a i=a u) ∧ (∀ e, b e=a u) := by
  constructor
  · intro i
    exact (h i v).trans (h u v).symm
  · exact fun e => (h u e).symm

end ArcPrym
