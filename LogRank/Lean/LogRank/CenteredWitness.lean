module

public import LogRank.OppositeWitness

/-! A witness may be specified directly in an exponential
dictionary on row differences. A finite list of monomials suffices.
The positive part of the squared norm is charged only once. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Angle

open Finset Matrix
variable {I J X Y Z : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y] [Fintype Z]
  {A B C D H G P Q R S T U V : Matrix I I ℝ} {M : Matrix I J ℝ}

open Real
variable {a b t : ℝ} {z : X → Z → ℝ} {p : X → ℝ}


variable {s : X → ℝ} {x : X} {c : ℝ}

def centeredForm (z : X → Z → ℝ) (t : ℝ) (x : X) :=
  (centered t z x).map Real.exp

theorem norm_pair (z : X → Z → ℝ) (t : ℝ) (x : X) (u : X → ℝ) :
    localize z x t u ⬝ᵥ centeredForm z t x *ᵥ localize z x t u =
    u ⬝ᵥ kernel t z *ᵥ u := by
  simp only [dotProduct,mulVec,Finset.mul_sum,centeredForm,Matrix.map_apply]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [reanchor t z x i j]
  unfold localize
  ring

def Germ (z : X → Z → ℝ) (t : ℝ) (x : X) (s : X → ℝ) (c : ℝ) :=
  ∃ w : X → ℝ, w x = 1 ∧ (∀ i, s i ≠ s x → w i = 0) ∧
    ∀ u : X → ℝ, 4*c*(u ⬝ᵥ w)^2 ≤ (1+4*c)*(u ⬝ᵥ centeredForm z t x *ᵥ u)

theorem Germ.separates (hg : Germ z t x s c) (ht : 0 ≤ t) (hc : 0 < c) :
    Separates (kernel t z) x s c := by
  obtain ⟨w,hw,hu,hb⟩ := hg
  let y := target z x t w
  have hh (u) : 4*c*(u ⬝ᵥ y)^2 ≤ (1+4*c)*(u ⬝ᵥ kernel t z *ᵥ u) := by
    have h := hb (localize z x t u)
    rw [norm_pair] at h
    have he : localize z x t u ⬝ᵥ w = u ⬝ᵥ y := by
      simp only [localize,y,target,dotProduct,mul_assoc,mul_left_comm]
    rwa [he] at h
  have hp := kernel_pos ht z
  obtain ⟨v,hv⟩ := solve (v := y) hp (fun u h => by
    have hx := hh u
    rw [h,dotProduct_zero,mul_zero] at hx
    exact sq_eq_zero_iff.mp (le_antisymm
      (nonpos_of_mul_nonpos_right hx (by positivity)) (sq_nonneg _)))
  apply (separates_iff hp (g_diag _ _) hc).mpr
  refine ⟨v,?_,?_,?_⟩
  · unfold y at hv
    rw [hv,target,hw,show kernel t z x x = 1 from g_diag _ _,one_mul]
  · intro i hi
    rw [hv]
    change kernel t z i x * w i = 0
    rw [hu i hi,mul_zero]
  have h := hh v
  rw [← hv] at h
  rcases (form_pos hp v).eq_or_lt with he|he
  · rw [← he]
    linarith only [hc]
  apply le_of_mul_le_mul_right _ he
  linarith only [h]

theorem Germ.of_features {A : Matrix X J ℝ} (v : J → ℝ)
    (hc : 0 ≤ c) (hv : 4*c*(v ⬝ᵥ v-1) ≤ 1)
    (hh : (centeredForm z t x - A*Aᵀ).PosSemidef)
    (hx : (A *ᵥ v) x = 1) (hs : ∀ i, s i ≠ s x → (A *ᵥ v) i = 0) :
    Germ z t x s c := by
  refine ⟨A *ᵥ v,hx,hs,fun u => ?_⟩
  have h₁ := form_pos hh u
  rw [sub_mulVec,dotProduct_sub,← mulVec_mulVec,dotProduct_mulVec u A,← mulVec_transpose,
    sub_nonneg] at h₁
  rw [dotProduct_mulVec,← mulVec_transpose]
  apply (mul_le_mul_of_nonneg_left (cs _ _) (by positivity : (0:ℝ) ≤ 4*c)).trans
  have h₂ : 4*c*(v ⬝ᵥ v) ≤ 1+4*c := by linarith only [hv]
  rw [mul_left_comm, mul_comm _ (4*c*(v ⬝ᵥ v))]
  exact mul_le_mul h₂ h₁ (nn _) (by positivity)

end LogRank.Angle
