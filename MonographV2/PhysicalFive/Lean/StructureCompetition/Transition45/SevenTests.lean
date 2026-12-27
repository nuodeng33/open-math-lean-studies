module

public import StructureCompetition.Transition45.RegularTest

/-! The seven local derivative tests and the four normal rows expressed without choosing any inverse branches. -/

@[expose] public section

namespace StructureCompetition.Transition45
open Filter Topology Set
noncomputable section

variable {P X Y : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {p : P} {a : X} {F : P × X → Y} {w : P → ℝ}
    {A : X ≃L[ℝ] Track × ℝ} {B : Y ≃L[ℝ] Track × ℝ}
    {s : Bool → P → Track × ℝ}
variable {G : Set (P × X)} {α β : X →L[ℝ] ℝ} {y : Site → X} {N : Fin 4 → P → ℝ}
    {b : ∀ i, Tag i → P → X} {W : P → Shape}

structure SevenTests (F : P × X → Y) (G : Set (P × X)) (α β : X →L[ℝ] ℝ)
    (p : P) (y : Site → X) (N : Fin 4 → P → ℝ) : Prop where
  separate : Function.Injective y
  regular : ∀ i, RegularTest F p (y (.inl i))
  ordinary_guard : ∀ j, G ∈ 𝓝 (p,y (ordinary j))
  contact_guard : ∀ᶠ z in 𝓝 (p,y contactSite), z ∈ G ↔ 0 < discrim α β z.2
  double_zero : α (y contactSite) = 0 ∧ β (y contactSite) = 0
  disc_row : ∀ q, β (motion F p (y contactSite) q) = N 0 q
  mixed_guard : ∀ j, G ∈ 𝓝 (p,y (mixed j))
  mixed_test : ∀ j, MixedTest F p (y (mixed j)) (N j.succ)

def sevenBranches (r : Fin 3 ⊕ Unit → P → X) (s : Fin 3 → Bool → P → X) :
    ∀ i : Site, Tag i → P → X
  | .inl j,_ => r j
  | .inr j,i => s j i

def fourWalls (D : P → ℝ) (w : Fin 3 → P → ℝ) (q : P) : Shape :=
  Fin.cons (D q) (fun i => w i q)

theorem SevenTests.contact_row (h : SevenTests F G α β p y N)
    {r : P → X} (ha : AnalyticAt ℝ r p) (hb : Branch F 0 p (y contactSite) r) (q : P) :
    fderiv ℝ (discrim α β ∘ r) p q = -4 * N 0 q := by
  have hr : RegularTest F p (y contactSite) := h.regular (.inr ())
  rw [discrim_derivative α β ha (by rw [hb.start,h.double_zero.1]),
    hr.speed ha hb,h.disc_row]

end
end StructureCompetition.Transition45
