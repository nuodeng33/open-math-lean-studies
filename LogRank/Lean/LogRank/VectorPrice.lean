module

public import LogRank.ScalarPrice

/-! The relaxation runs over arbitrary finite Euclidean dimensions.
For each fixed objective all attainable scores are bounded above. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.SignTest

open Finset LogRank.Positive
variable {X Y I : Type} [Fintype I] {G : X → Y → ℝ}

def gramPair (a : X → I → ℝ) (b : Y → I → ℝ) (x : X) (y : Y) := ∑ i, a x i*b y i

def Feasible (Z : X → Y → ℝ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (a : X → J → ℝ) (b : Y → J → ℝ),
    (∀ x, Ball (a x)) ∧ (∀ y, Ball (b y)) ∧ Z = gramPair a b

def objectives (w : X → Y → ℝ) (S : Finset X) (T : Finset Y) :=
  {z : ℝ | ∃ Z, Feasible Z ∧ z = score w Z S T}

theorem Feasible.bounded (h : Feasible G) (x : X) (y : Y) : |G x y| ≤ 1 := by
  obtain ⟨J,_,a,b,ha,hb,rfl⟩ := h
  have he := (sum_mul_sq_le_sq_mul_sq univ (a x) (b y)).trans
    (mul_le_mul (ha x) (hb y) (sum_nonneg fun _ _ => sq_nonneg _) zero_le_one)
  rw [mul_one,← sq_abs] at he
  unfold gramPair
  nlinarith

theorem finite_price (w : X → Y → ℝ) (S : Finset X) (T : Finset Y) :
    BddAbove (objectives w S T) := by
  refine ⟨box (fun x y => |w x y|) S T,?_⟩
  rintro z ⟨Z,hZ,rfl⟩
  apply Coupling.box_mono
  intro x y
  change Z x y*w x y ≤ _
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (hZ.bounded x y)

theorem test_le {w G : X → Y → ℝ} {S : Finset X} {T : Finset Y} (hG : Feasible G) :
    score w G S T ≤ sSup (objectives w S T) :=
  le_csSup (finite_price _ _ _) ⟨G,hG,rfl⟩

theorem test_exists (w : X → Y → ℝ) (S : Finset X) (T : Finset Y) :
    (objectives w S T).Nonempty := by
  let a : X → Unit → ℝ := fun _ _ => 0
  let b : Y → Unit → ℝ := fun _ _ => 0
  exact ⟨_,gramPair a b,⟨Unit,inferInstance,a,b,by simp [Ball,a],by simp [Ball,b],rfl⟩,rfl⟩

theorem Feasible.neg (hG : Feasible G) : Feasible (-G) := by
  obtain ⟨J,_,a,b,ha,hb,rfl⟩ := hG
  exact ⟨J,inferInstance,(-a),b,fun x => by simpa [Ball] using ha x,hb,
    by funext x y; simp [gramPair]⟩

end LogRank.SignTest
