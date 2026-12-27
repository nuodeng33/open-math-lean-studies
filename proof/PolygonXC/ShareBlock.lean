module

public import PolygonXC.ShareDictionary
public import PolygonXC.ShareResidual

/-!
# Sharing one generator per label

For a chosen block and a line of slope inside its interval, the shared columns reproduce
the interpolated slack on all rows of that block. At an arbitrary row the contribution
is the local slack multiplied by the ratio of the two positive scales. Endpoint comparison
then gives a five-column nonnegative representation of the difference.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace PolygonXC.Share

variable {I K U : Type} [LinearOrder I] [LinearOrder K]

/-- The comparison concerns only two endpoint lines for each block. -/
structure Scales (p : Axis I) (q : Frame I K) (row : K × U → I) (α : K × U → ℝ) : Prop where
  pos : ∀ u, 0 < α u
  endpoint : ∀ i u r, (r = q.L i 2 ∨ r = q.R i 2) →
    α (i, u.2) * p.d (row (i, u.2)) r ≤ α u * p.d (row u) r

omit [LinearOrder K] in
private lemma label_dictionary [Fintype U] (α : K × U → ℝ) (ha : ∀ u, 0 < α u) :
    ∃ D : Dictionary (K × U) U, ∀ (i : K) (f : U → ℝ), (∀ j, 0 ≤ f j) →
      D.Represents (fun u ↦ α (i, u.2) / α u * f u.2) := by
  classical
  let A : Dictionary (K × U) U :=
    { row := fun u j ↦ if j = u.2 then (α u)⁻¹ else 0
      nn := by
        intro u j
        split
        · exact (inv_pos.mpr (ha u)).le
        · exact le_rfl }
  refine ⟨A, fun i f hf ↦ ?_⟩
  refine ⟨fun j ↦ α (i, j) * f j, fun j ↦ mul_nonneg (ha _).le (hf j), fun u ↦ ?_⟩
  simp [A, ite_mul, div_eq_mul_inv]
  ring

variable (p : Axis I) (q : Frame I K) (row : K × U → I) (α : K × U → ℝ)

/-- Choose the residual generators for one block simultaneously for all its lines. -/
private lemma block_dictionary (hr : ∀ u, q.Has u.1 (row u)) (ha : Scales p q row α)
    (i : K) :
    ∃ D : Dictionary (K × U) (Fin 5), ∀ z c : ℝ,
      0 ≤ z → z ≤ 1 → 0 ≤ c → (∀ j, 0 ≤ blend p (q.L i 2) (q.R i 2) z c j) →
      D.Represents (fun u ↦ blend p (q.L i 2) (q.R i 2) z c (row u) -
        α (i, u.2) / α u * blend p (q.L i 2) (q.R i 2) z c (row (i, u.2))) := by
  let L := q.L i 2
  let R := q.R i 2
  let δ := fun u : K × U ↦ α (i, u.2) / α u
  have hd (u : K × U) : 0 ≤ δ u := div_nonneg (ha.pos _).le (ha.pos _).le
  have hside (u : K × U) : 1 ≤ δ u ∨ row u ≤ L ∨ R ≤ row u := by
    rcases lt_trichotomy u.1 i with h | h | h
    · exact .inr (.inl (q.ordered (hr u) (q.low i) h).le)
    · left
      change 1 ≤ α (i, u.2) / α u
      rw [← h, Prod.mk.eta, div_self (ha.pos u).ne']
    · exact .inr (.inr (q.ordered (q.high i) (hr u) h).le)
  have hcmp (u : K × U) (r : I) (hr' : r = L ∨ r = R) :
      δ u * p.d (row (i, u.2)) r ≤ p.d (row u) r := by
    unfold δ
    rw [div_mul_eq_mul_div, div_le_iff₀ (ha.pos u), mul_comm (p.d (row u) r)]
    exact ha.endpoint i u r hr'
  have hres (u : K × U) := residual_row p (hr (i, u.2)).1 (hr (i, u.2)).2 (hd u)
    (hside u) (hcmp u L (.inl rfl)) (hcmp u R (.inr rfl))
  choose A hnn hrep using hres
  refine ⟨⟨A, hnn⟩, fun z c hz hz' hc hnonneg ↦ ?_⟩
  exact ⟨weights p L R z c, weights_nn p hz hz' hc hnonneg, fun u ↦ hrep u z c⟩

/-- One shared column per label, one constant, and five residual columns per block. -/
lemma interior_dictionary [Fintype K] [Fintype U] (hr : ∀ u, q.Has u.1 (row u))
    (ha : Scales p q row α) :
    ∃ D : Dictionary (K × U) ((U ⊕ (K × Fin 5)) ⊕ Unit), ∀ l : Lines p.x p.y,
      (∃ i, p.s (q.L i 2) ≤ l.1.1 ∧ l.1.1 ≤ p.s (q.R i 2)) →
      D.Represents (fun u ↦ lowerSlack p.x p.y (row u) l) := by
  obtain ⟨A, hA⟩ := label_dictionary α ha.pos
  choose B hB using block_dictionary p q row α hr ha
  refine ⟨(A.join (Dictionary.family B)).join (Dictionary.ones _), fun l hl ↦ ?_⟩
  obtain ⟨i, hlo, hhi⟩ := hl
  obtain ⟨z, c, t, hz, hz', hc, ht, hnn, heq⟩ := blend_of_line p (q.strict i 2) l hlo hhi
  have h₁ := hA i (fun j ↦ blend p (q.L i 2) (q.R i 2) z c (row (i, j))) (fun _ ↦ hnn _)
  have h₂ := Dictionary.represents_family B i (hB i z c hz hz' hc hnn)
  have hsum := (h₁.join_add h₂).join_add (Dictionary.represents_const ht)
  convert hsum using 1
  funext u
  simp only [Pi.add_apply, heq]
  ring

end PolygonXC.Share
