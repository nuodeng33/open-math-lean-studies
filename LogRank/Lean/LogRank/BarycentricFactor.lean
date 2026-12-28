module

public import LogRank.SaddleShift

/-! For a bounded real matrix a maximum-determinant row basis
gives two lists of bounded coordinates that pair to every entry. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Saddle

open Finset Polynomial
variable {n d k r : ℕ} {a b M : ℝ} {P : ℝ[X]}

variable {g : Curve r} {p q : Vec r} {L : Set (Vec r)} {σ : ℝ}

variable {A B I : Type} [Fintype A] [Fintype B] [Fintype I]
    {F : Matrix A B ℝ} {w : I → ℝ}

theorem factor (hf : ∀ x y, |F x y| ≤ 1) :
    ∃ (a : A → Vec F.rank) (b : B → Vec F.rank),
      (∀ x, unit (a x)) ∧ (∀ y, unit (b y)) ∧ ∀ x y, dot (a x) (b y) = F x y := by
  obtain ⟨c,s,he,hp,hm⟩ := Scores.largest F
  let T := F.submatrix s c
  let z := fun x j => F x (c j)
  let a := fun x i => (T.updateRow i (z x)).det / T.det
  have hn : 0 < |T.det| := hp
  refine ⟨a,fun y i => F (s i) y,fun x i => ?_,fun y i => hf _ y,fun x y => ?_⟩
  · have hv : T.updateRow i (z x) = F.submatrix (Function.update s i x) c := by
      ext j k
      by_cases hj : j = i <;> simp [T,z,Matrix.updateRow_apply,hj]
    unfold a
    rw [abs_div,hv]
    exact div_le_one_of_le₀ (hm _) hn.le
  obtain ⟨D,hD⟩ := Scores.column_read F c he y
  have h₁ : D (z x) = F x y := hD x
  have h₂ i : D (T i) = F (s i) y := hD _
  have ht : T.det * F x y = ∑ i, (T.updateRow i (z x)).det * F (s i) y := by
    simpa only [h₁,h₂] using Scores.cramer_sum T (z x) D
  unfold a dot
  simp only [div_mul_eq_mul_div,← sum_div,← ht]
  exact mul_div_cancel_left₀ _ (abs_pos.mp hn)

def polar (a : A → Vec r) : Set (Vec r) :=
  {v | unit v ∧ ∀ x, |dot (a x) v| ≤ 1}

omit [Fintype A] in
theorem polar_right {a : A → Vec r} {b : B → Vec r} {q : B → ℝ}
    (hb : ∀ y, b y ∈ polar a) (hq : Paths.Mass q) :
    center q b ∈ polar a := by
  refine ⟨center_unit hq (fun y => (hb y).1),fun x => ?_⟩
  rw [dot_center_right]
  exact abs_avg_le hq fun i => (hb i).2 x

theorem polar_left {a : A → Vec r} {p : A → ℝ}
    (ha : ∀ x, unit (a x)) (hp : Paths.Mass p) : Good (polar a) (center p a) :=
  center_good hp (fun x => ⟨ha x,fun _ h => h.2 x⟩)

end LogRank.Saddle
