import NodeJumpEigen

/-! Extracted matrix units generate all non-diagonal units and diagonal differences. -/

namespace NodeJump
variable {I K : Type*} [Fintype I] [Field K]

def bracket (x y : Tables I K) : Tables I K := fun p =>
  ∑ j : I, (x (p.1,j) * y (j,p.2) - y (p.1,j) * x (j,p.2))

def ClosedBracket (L : Set (Tables I K)) : Prop :=
  ∀ x ∈ L, ∀ y ∈ L, bracket x y ∈ L

/-- No proper nonempty subset spans a stable coordinate subspace. -/
def NoBlock (L : Set (Tables I K)) : Prop :=
  ∀ S : Set I, S.Nonempty →
    (∀ i j, j ∈ S → (∃ x ∈ L, x (i,j) ≠ 0) → i ∈ S) → ∀ i, i ∈ S

variable [DecidableEq I]

theorem mul_unit (i j k l : I) (p : I × I) :
    (∑ b : I, (elt i j (p.1,b) : K) * elt k l (b,p.2)) =
      if j = k then elt i l p else 0 := by
  rw [Finset.sum_eq_single j]
  · rcases p with ⟨u,v⟩
    by_cases hu : u = i <;> by_cases hv : v = l <;>
      by_cases hj : j = k <;> simp [elt,hu,hv,hj]
  · intro b _ hn
    simp [elt, hn]
  · simp

theorem comm_step {i k : I} (j : I) (h : i ≠ k) :
    bracket (elt i j) (elt j k) = (elt i k : Tables I K) := by
  funext p
  unfold bracket
  rw [Finset.sum_sub_distrib,mul_unit,mul_unit]
  simp [Ne.symm h]

theorem comm_diag (i j : I) :
    bracket (elt i j) (elt j i) =
      (fun p => elt i i p - elt j j p : Tables I K) := by
  funext p
  unfold bracket
  rw [Finset.sum_sub_distrib,mul_unit,mul_unit]
  simp

def ContainsSL (L : Set (Tables I K)) : Prop :=
  ∀ i j, i ≠ j → elt i j ∈ L ∧ (fun p => elt i i p - elt j j p) ∈ L

def Supports (L : Set (Tables I K)) : Prop :=
  ∀ i j, i ≠ j → (∃ x ∈ L, x (i,j) ≠ 0) → elt i j ∈ L

theorem fill_column {L : Set (Tables I K)}
    (hl : ClosedBracket L) (hi : NoBlock L) (hs : Supports L)
    (j : I) : ∀ i, i = j ∨ elt i j ∈ L := by
  let S : Set I := {i | i = j ∨ elt i j ∈ L}
  apply hi S ⟨j,Or.inl rfl⟩
  intro i k hk hx
  change i = j ∨ elt i j ∈ L
  by_cases he : i = j
  · exact Or.inl he
  by_cases hik : i = k
  · subst i
    exact hk
  have eik := hs i k hik hx
  rcases hk with hk|hk
  · subst k
    exact Or.inr eik
  exact Or.inr (by rw [← comm_step k he]; exact hl _ eik _ hk)

theorem all_units {L : Set (Tables I K)}
    (hl : ClosedBracket L) (hi : NoBlock L) (hs : Supports L) :
    ContainsSL L := by
  intro i j hij
  have eij := (fill_column hl hi hs j i).resolve_left hij
  have eji := (fill_column hl hi hs i j).resolve_left (Ne.symm hij)
  refine ⟨eij,?_⟩
  rw [← comm_diag]
  exact hl _ eij _ eji

variable {A G : Type*} [Fintype A] [DecidableEq A] [AddCommGroup G]

theorem isolated_sl {b : (Slot A → ℤ) →+ G} {ρ : G → K}
    (hb : Complete b) (hr : Faithful ρ)
    {L : Set (Tables (Slot A) K)} (hl : Lin L)
    (hv : Stable L (ratio b ρ)) (hc : ClosedBracket L) (hi : NoBlock L) :
    ContainsSL L :=
  all_units hc hi (fun _ _ h => isolate hb hr hl hv h)

end NodeJump
