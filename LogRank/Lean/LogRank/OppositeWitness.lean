module

public import LogRank.CreditRecursion

/-! A separate certificate can be used at each anchor. It has
value one there and vanishes on the opposite answers. Its values
on all other agreeing rows are unrestricted. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Angle

open Finset Matrix
variable {I J X Y Z : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y] [Fintype Z]
  {A B C D H G P Q R S T U V : Matrix I I ℝ} {M : Matrix I J ℝ}

open Real
variable {a b t : ℝ} {z : X → Z → ℝ} {p : X → ℝ}


variable {K : Matrix X X ℝ} {x : X} {s v : X → ℝ} {c : ℝ}

def Witness (K : Matrix X X ℝ) (x : X) (s : X → ℝ) (c : ℝ) (v : X → ℝ) :=
  (K *ᵥ v) x = 1 ∧ (∀ i, s i ≠ s x → (K *ᵥ v) i = 0) ∧
    4*c * (v ⬝ᵥ K *ᵥ v - 1) ≤ 1

theorem Witness.opposite (h : Witness K x s c v)
    {u : X → ℝ} (hu : ∀ i, s i = s x → u i = 0) : u ⬝ᵥ K *ᵥ v = 0 := by
  apply sum_eq_zero
  intro i _
  by_cases he : s i = s x
  · exact mul_eq_zero_of_left (hu i he) _
  exact mul_eq_zero_of_right _ (h.2.1 i he)

theorem Witness.separates (h : Witness K x s c v) (hk : K.PosSemidef)
    (hx : K x x = 1) (hc : 0 ≤ c) : Separates K x s c := by
  classical
  let e : X → ℝ := Pi.single x 1
  let w := (1+4*c) • e - (4*c) • v
  have hu : e ⬝ᵥ K *ᵥ e = 1 := by
    unfold e
    rw [mulVec_single_one,single_dotProduct,col_apply,hx,one_mul]
  have he : e ⬝ᵥ K *ᵥ v = 1 := by unfold e; rw [single_dotProduct,one_mul,h.1]
  have he' : v ⬝ᵥ K *ᵥ e = 1 := by rw [adj hk,dotProduct_comm,he]
  have hw : w ⬝ᵥ K *ᵥ w ≤ 1+4*c := by
    simp only [w,sub_dotProduct,mulVec_sub,mulVec_smul,smul_dotProduct,dotProduct_sub,
      dotProduct_smul,smul_eq_mul,hu,he,he']
    linarith only [mul_le_mul_of_nonneg_left h.2.2 hc]
  refine ⟨hc,hk,fun u hz => ?_⟩
  have hh := (form_cs hk u w).trans (mul_le_mul_of_nonneg_left hw (form_pos hk u))
  have hv : u ⬝ᵥ K *ᵥ w = (1+4*c)*(u ⬝ᵥ K.col x) := by
    unfold w e
    rw [mulVec_sub,mulVec_smul,mulVec_smul,dotProduct_sub,dotProduct_smul,
      dotProduct_smul,h.opposite hz,mulVec_single_one]
    simp
  rw [hv,mul_pow] at hh
  apply le_of_mul_le_mul_right _ (by positivity : 0 < 1+4*c)
  linarith only [hh]

theorem cancel_opposites (hk : K.PosSemidef) (x : X) (s : X → ℝ) :
    ∃ u, (∀ i, s i = s x → u i = (0:ℝ)) ∧
      (∀ i, s i ≠ s x → (K *ᵥ u) i = K i x) := by
  classical
  let d := fun i => if s i = s x then (0:ℝ) else 1
  let D := diagonal d
  obtain ⟨C,hc⟩ := rep_pos hk
  obtain ⟨v,hv⟩ := Ridge.split_orthogonal (C * D) (C *ᵥ Pi.single x (1:ℝ))
  have hd : Dᵀ = D := diagonal_transpose _
  have hm (w : X → ℝ) (i : X) : (D *ᵥ w) i = d i * w i := by
    simp [D,mulVec,dotProduct,diagonal_apply,ite_mul]
  refine ⟨D *ᵥ v,fun i hi => by simp [hm,d,hi],fun i hi => ?_⟩
  rw [transpose_mul,hd,← mulVec_mulVec,← mulVec_mulVec v,mulVec_sub,
    mulVec_mulVec,mulVec_mulVec,show Cᵀ*C=K from hc,mulVec_single_one] at hv
  have hh := congrFun hv i
  rw [hm,show d i = 1 by simp [d,hi],one_mul,Pi.sub_apply,Pi.zero_apply,sub_eq_zero,
    col_apply] at hh
  exact hh.symm

theorem separates_iff (hk : K.PosSemidef) (hx : K x x = 1) (hc : 0 < c) :
    Separates K x s c ↔ ∃ v, Witness K x s c v := by
  classical
  refine ⟨fun h => ?_,fun ⟨v,hv⟩ => hv.separates hk hx hc.le⟩
  obtain ⟨u,hu,he⟩ := cancel_opposites hk x s
  let w : X → ℝ := Pi.single x 1 - u
  have hw (i) (hi : s i ≠ s x) : (K *ᵥ w) i = 0 := by
    unfold w
    rw [mulVec_sub,mulVec_single_one,Pi.sub_apply,col_apply,he i hi,sub_self]
  have hzero : u ⬝ᵥ K *ᵥ w = 0 := by
    apply sum_eq_zero
    intro i _
    by_cases hi : s i = s x
    · rw [hu i hi,zero_mul]
    rw [hw i hi,mul_zero]
  let a := u ⬝ᵥ K *ᵥ u
  let q := 1-a
  have hu' : u ⬝ᵥ K.col x = a := by
    unfold w at hzero
    rwa [mulVec_sub,mulVec_single_one,dotProduct_sub,sub_eq_zero] at hzero
  have hq : (K *ᵥ w) x = q := by
    unfold w
    rw [mulVec_sub,mulVec_single_one,Pi.sub_apply,col_apply,hx]
    have ha : K.col x = K x := congrArg (fun B => B x) (sym hk)
    rw [ha,dotProduct_comm] at hu'
    exact congrArg (1-·) hu'
  have h1 : w ⬝ᵥ K *ᵥ w = q :=
    show (Pi.single x 1 - u) ⬝ᵥ K *ᵥ w = q by
      rw [sub_dotProduct,single_dotProduct,hq,one_mul,hzero,sub_zero]
  have hb : (1+4*c)*a ≤ 1 := by
    rcases (form_pos hk u).eq_or_lt with h0|h0
    · rw [show a = 0 from h0.symm,mul_zero]; exact zero_le_one
    have h2 := h.2.2 u hu
    rw [hu',sq,← mul_assoc] at h2
    exact le_of_mul_le_mul_right (h2.trans (one_mul a).ge) h0
  have hp : 0 < q := by
    unfold q
    have ha : 0 ≤ a := form_pos hk _
    by_contra! hneg
    nlinarith only [hneg,hb,hc]
  refine ⟨q⁻¹ • w,?_,?_,?_⟩
  · rw [mulVec_smul,Pi.smul_apply,smul_eq_mul,hq,inv_mul_cancel₀ hp.ne']
  · intro i hi
    rw [mulVec_smul,Pi.smul_apply,smul_eq_mul,hw i hi,mul_zero]
  rw [mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,h1,
    inv_mul_cancel₀ hp.ne',mul_one]
  apply le_of_mul_le_mul_right _ hp
  rw [mul_assoc,sub_mul,inv_mul_cancel₀ hp.ne']
  unfold q
  linarith only [hb]

end LogRank.Angle
