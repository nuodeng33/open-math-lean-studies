module

public import LogRank.RetainedMass

/-! Split the public lottery on an arbitrary set of branch
labels. The mass here is the joint probability of selecting
such a branch and seeing a true output on independent fair
input words. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Saddle

open Finset Real
variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    {a b u v : ℝ} {w s t : I → ℝ} {F : Matrix X Y ℝ} {r n k h : ℕ}

open Paths
variable {d m : ℕ} {T : Potential X Y}

open LogRank.Positive PolygonXC

variable {P : Bits d → X → ℝ} {Q : Bits d → Y → ℝ}

variable {G : Matrix (Bits (m^2)) (Bits (m^2)) ℝ}

variable {W : J → ℝ} {f : J → Bits (m^2) → Bits (m^2) → Bool}

open scoped Classical

def picked (W : J → ℝ) (f : J → Bits d → Bits d → Bool) (S : Set J) :=
  lottery W (fun j => bitMatrix (if j ∈ S then f j else fun _ _ => false))

def accepted (W : J → ℝ) (f : J → Bits d → Bits d → Bool) (S : Set J) :=
  avg W fun j => if j ∈ S then densityOf (bitMatrix (f j)) else 0

theorem picked_nn (hw : Mass W) (f : J → Bits d → Bits d → Bool) (S : Set J) (x y) :
    0 ≤ picked W f S x y := avg_nn hw fun _ => bit_nn _ _ _

theorem picked_sum (W : J → ℝ) (f : J → Bits d → Bits d → Bool) (S : Set J) :
    picked W f S + picked W f Sᶜ = lottery W (fun j => bitMatrix (f j)) := by
  ext x y
  simp only [picked,lottery,Matrix.add_apply,Matrix.of_apply,← avg_plus]
  apply congrArg (avg W)
  funext j
  by_cases hj : j ∈ S <;> simp [hj]

theorem picked_density (W : J → ℝ) (f : J → Bits d → Bits d → Bool) (S : Set J) :
    densityOf (picked W f S) = accepted W f S := by
  change pair (picked W f S) (fair _) (fair _) = _
  rw [picked,blend_mean,accepted]
  apply congrArg (avg W)
  funext j
  by_cases hj : j ∈ S
  · rw [ite_eq_left hj,ite_eq_left hj]
    rfl
  rw [ite_eq_right hj,ite_eq_right hj]
  simp [pair,avg]

theorem picked_price (hw : Mass W) {f : J → Bits d → Bits d → Bool} {S : Set J}
    (hs : ∀ j ∈ S, Computes (f j) h) :
    ∃ T, Relative (picked W f S) (2^h) T := by
  apply public_depth hw
  intro j
  split
  next hj => exact hs j hj
  exact ⟨.leaf false,rfl,Nat.zero_le _⟩

theorem accepted_le (hw : Mass W) (f : J → Bits d → Bits d → Bool) (S : Set J) :
    accepted W f S ≤ densityOf (lottery W (fun j => bitMatrix (f j))) := by
  rw [← picked_density,← picked_sum W f S]
  exact avg_mono (fair_mass _) fun x => avg_mono (fair_mass _) fun y =>
    le_add_of_nonneg_right (picked_nn hw f Sᶜ x y)

end LogRank.Saddle
