module

public import LogRank.CenteredBill

/-! Exact positive matrix formulation of the reciprocal cost of a
centered readout. All statements also apply to singular Gram matrices. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Angle

open Finset Matrix
variable {I J X Y Z : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y] [Fintype Z]
  {A B C D H G P Q R S T U V : Matrix I I ℝ} {M : Matrix I J ℝ}

open Real
variable {a b t : ℝ} {z : X → Z → ℝ} {p : X → ℝ}


def centerGram (A : Matrix X X ℝ) (x : X) :=
  A - vecMulVec (A.col x) (A.col x)

def signal (A : Matrix X X ℝ) (x : X) (f : X → ℝ) :=
  fun i => A i x * (f i-f x)

def credit (A : Matrix X X ℝ) (x : X) (f : X → ℝ) (c : ℝ) :=
  0 ≤ c ∧ (centerGram A x - c • vecMulVec (signal A x f) (signal A x f)).PosSemidef

theorem quad_rank_one (v u : I → ℝ) :
    u ⬝ᵥ vecMulVec v v *ᵥ u = (u ⬝ᵥ v)^2 := by
  have he : vecMulVec v v *ᵥ u = (v ⬝ᵥ u) • v := by
    ext i
    simp only [mulVec,dotProduct,vecMulVec_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_mul]
    apply sum_congr rfl
    intro j _
    ring
  rw [he,dotProduct_smul,smul_eq_mul,dotProduct_comm v u,sq]

theorem form_cs (h : A.PosSemidef) (u v : I → ℝ) :
    (u ⬝ᵥ A *ᵥ v)^2 ≤ (u ⬝ᵥ A *ᵥ u) * (v ⬝ᵥ A *ᵥ v) := by
  classical
  obtain ⟨W,hw,he⟩ := root_exists h
  rw [← he,← mulVec_mulVec,← mulVec_mulVec,adj hw,adj hw u,adj hw v]
  exact cs _ _

theorem form_pos (h : A.PosSemidef) (u : I → ℝ) : 0 ≤ u ⬝ᵥ A *ᵥ u := by
  simpa only [star_trivial] using h.dotProduct_mulVec_nonneg u

theorem center_pos (h : A.PosSemidef) (x : I) (hx : A x x = 1) :
    (centerGram A x).PosSemidef := by
  classical
  refine posSemidef_iff_dotProduct_mulVec.mpr
    ⟨h.isHermitian.sub (outer _).isHermitian,fun u => ?_⟩
  have hh := form_cs h u (Pi.single x 1)
  rw [mulVec_single_one,single_dotProduct,col_apply,hx,one_mul,mul_one] at hh
  rw [star_trivial,centerGram,sub_mulVec,dotProduct_sub,quad_rank_one]
  exact sub_nonneg.mpr hh

variable {x : I} {f : I → ℝ} {v : I → ℝ} {c : ℝ}

theorem off_anchor (h : A.PosSemidef) (hv : A *ᵥ v = signal A x f) :
    centerGram A x *ᵥ v = A *ᵥ v := by
  have h0 : A.col x ⬝ᵥ v = 0 := by
    have hx : A.col x = A x := congrArg (fun B => B x) (sym h)
    rw [hx]
    change (A *ᵥ v) x = _
    simp [hv,signal]
  rw [centerGram,sub_mulVec,vecMulVec_mulVec,h0]
  simp

theorem credit_iff (h : A.PosSemidef) (hx : A x x = 1)
    (hv : A *ᵥ v = signal A x f) (hc : 0 ≤ c) :
    credit A x f c ↔ c * (v ⬝ᵥ A *ᵥ v) ≤ 1 := by
  have hh := off_anchor h hv
  have hp := center_pos h x hx
  constructor
  · intro he
    have hi := form_pos he.2 v
    rw [sub_mulVec,dotProduct_sub,hh,smul_mulVec,dotProduct_smul,smul_eq_mul,quad_rank_one,
      ← hv] at hi
    by_cases hz : v ⬝ᵥ A *ᵥ v = 0
    · simp [hz]
    have hpos := lt_of_le_of_ne (form_pos h v) (Ne.symm hz)
    apply le_of_mul_le_mul_right _ hpos
    linarith only [hi]
  intro he
  refine ⟨hc,posSemidef_iff_dotProduct_mulVec.mpr
    ⟨hp.isHermitian.sub ((outer _).smul hc).isHermitian,fun u => ?_⟩⟩
  rw [star_trivial,sub_mulVec,dotProduct_sub,smul_mulVec,dotProduct_smul,smul_eq_mul,
    quad_rank_one,← hv,← hh]
  have hcs := mul_le_mul_of_nonneg_left (form_cs hp u v) hc
  rw [← hh] at he
  rw [mul_left_comm c (u ⬝ᵥ centerGram A x *ᵥ u)] at hcs
  exact sub_nonneg.mpr (hcs.trans (mul_le_of_le_one_right (form_pos hp u) he))

variable {F : Matrix X I ℝ} {S : X → Matrix X I ℝ}

theorem Fit.credit_spec (h : Fit z t F S) (ht : 0 ≤ t) (x : X) (v : I → ℝ) (hc : 0 ≤ c) :
    credit (kernel t z) x (F *ᵥ v) c ↔
    c * (v ⬝ᵥ bill z t S x *ᵥ v - ((F *ᵥ v) x)^2) ≤ 1 := by
  obtain ⟨u,hu,he⟩ := h.center x v
  rw [← he]
  exact credit_iff (kernel_pos ht z) (g_diag _ _) hu hc

end LogRank.Angle
