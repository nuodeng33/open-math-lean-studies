module

public import TensorFrontiers.TR10.Cubic.Upper.Check.Pair
public import TensorFrontiers.TR10.Cubic.Upper.Cofactors

/-! From the finite tests to the complex cochains and the cubic construction. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TensorFrontiers.TR10.Cubic.Upper.Check

variable {n m : ℕ} {T : Fin 4 → Fin n} {f b : Edges n} {near : Near n}
    {F : Faces n m} {p : Fin m → Fin n → ℂ} {c : Fin m → ℂ}

def primaryEdge (f : Edges n) (a : Fin 4) (i j : Fin n) : ℂ := edge f a i j
def secondaryEdge (b : Edges n) (a : Fin 4) (i j : Fin n) : ℂ := (twice b a i j : ℂ) / 2

theorem mass_eq (f : Edges n) (i j : Fin n) :
    (mass f i j : ℂ) = ∑ a, primaryEdge f a i j := by
  simp [mass,primaryEdge,Fin.sum_univ_four]

theorem normalized (b : Edges n) (i j : Fin n) :
    (∑ a, secondaryEdge b a i j) = 0 := by
  simp [secondaryEdge,twice,Fin.sum_univ_four]
  ring

theorem Row.neighbor (h : Row T f b near) {i a} (hi : tag (T i) = some a)
    (j : Fin 4) : near (T j) = some a := by
  have ha := h.adj i
  simp only [adjacent,hi,all4_ok,beq_iff_eq] at ha
  exact ha j

theorem Row.boundary (h : Row T f b near) {i a} (hi : near (T i) = some a)
    (j : Fin 4) :
    (∀ e, secondaryEdge b e (T 0) (T j) = 0) ∧
      ∀ e, e ≠ a → primaryEdge f e (T 0) (T j) = 0 := by
  have hc := h.coll i
  simp only [collar,hi,all4_ok,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at hc
  constructor
  · intro e
    simp [secondaryEdge,(hc j e).1]
  intro e he
  simp [primaryEdge,(hc j e).2.resolve_left he]

theorem support (hc : Circuits θ F p c) {u i} (hi : p u i ≠ 0) :
    ∃ s, F u s = i := by
  by_contra h
  exact hi (hc.zero u i h)

theorem cochains (hc : Circuits θ F p c) (hv : ∀ u, valid F f b near u = true) :
    Cochains p tag (fun u => F u 0) (primaryEdge f) (secondaryEdge b) := by
  have row (u : Fin m) := row_ok (hv u)
  refine ⟨fun u => ⟨hc.incidence _ _,(row u).left⟩,?_,?_,normalized b,?_,?_⟩
  · intro a u l i j hl hi hj htl hti htj
    obtain ⟨r,rfl⟩ := support hc hl
    obtain ⟨s,rfl⟩ := support hc hi
    obtain ⟨t,rfl⟩ := support hc hj
    have he := ((row u).pair r s).change_base ((row u).pair r t) ((row u).pair s t)
      a htl hti htj
    unfold primaryEdge
    exact_mod_cast he
  · intro a u l i j hl hi hj htl hti htj
    obtain ⟨r,rfl⟩ := support hc hl
    obtain ⟨s,rfl⟩ := support hc hi
    obtain ⟨t,rfl⟩ := support hc hj
    have he := ((row u).pair r s).change_alt ((row u).pair r t) ((row u).pair s t)
      a htl hti htj
    rw [← mass_eq,← mass_eq]
    unfold primaryEdge secondaryEdge
    rw [← sub_div,← add_div]
    congr 1
    exact_mod_cast he
  · intro u i j a d hti htj had hi
    by_contra hj
    obtain ⟨s,rfl⟩ := support hc hi
    obtain ⟨t,rfl⟩ := support hc hj
    exact had (Option.some.inj (((row u).neighbor hti s).symm.trans ((row u).neighbor htj s)))
  rintro i a ⟨u,j,hi,hj,htj⟩ t hit v hv'
  have hnear : near i = some a := by
    obtain ⟨r,rfl⟩ := support hc hi
    obtain ⟨s,rfl⟩ := support hc hj
    exact (row u).neighbor htj r
  obtain ⟨r,rfl⟩ := support hc hit
  obtain ⟨s,rfl⟩ := support hc hv'
  exact (row t).boundary hnear s

/-- The table verifier requires only the three independent algebraic inputs
for the columns. The cube relation is the weighted relation in the original space. -/
def build (hn : 12 ≤ n) (hc : Circuits θ F p c) (hb : cubes c p = 0)
    (hs : FullKernel θ p) (hv : ∀ u, valid F f b near u = true) :
    Data (Fin n) (Fin m) (Fin 4) where
  p := p
  c := c
  tag := tag
  base u := F u 0
  f := primaryEdge f
  b := secondaryEdge b
  θ := θ
  duals := duals
  faces := F
  corners := corners hn
  incidence := hc.incidence
  oriented := hc.oriented
  closed := cochains hc hv
  circuit := hb
  weights := hc.nonzero
  balanced := hc.balanced
  dual := paired hn
  triples := triples hn
  span_eq := hs

end TensorFrontiers.TR10.Cubic.Upper.Check
