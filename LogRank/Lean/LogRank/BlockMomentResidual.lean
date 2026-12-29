module

public import LogRank.BlockMomentAxis

/-! The discarded terms are recovered from the actual observed quadratic residual. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.BlockMoment

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real BlockTilt BlockQuad BlockComm PairLaw
variable {s t l α β ρ γ : ℝ}

variable [Fintype I] [Fintype Y]
  {f : X → Y → Bool} {a : X → I → ℝ} {B : Y → I → ℝ} {x : X}

variable {H R : Matrix I I ℝ}

def residual (f : X → Y → Bool) (a : X → I → ℝ) (B : Y → I → ℝ)
    (x : X) (H : Matrix I I ℝ) : Matrix X I ℝ :=
  Matrix.of fun i => let w := H *ᵥ (a i-a x)
                     slice f B x w *ᵥ w

theorem residual_dot (v : I → ℝ) (i : X) :
    residual f a B x H i ⬝ᵥ v =
      (H *ᵥ (a i-a x)) ⬝ᵥ (slice f B x v *ᵥ (H *ᵥ (a i-a x))) := by
  let w := H *ᵥ (a i - a x)
  change (slice f B x w *ᵥ w) ⬝ᵥ v = w ⬝ᵥ (slice f B x v *ᵥ w)
  rw [dotProduct_comm,form,symm,interchange f B x w v,dotProduct_comm]

theorem polar (h : Project H) {M : Matrix I I ℝ} (hm : Mᵀ = M) (v : I → ℝ) :
    v ⬝ᵥ ((1+H) *ᵥ (M *ᵥ ((1-H) *ᵥ v))) =
      v ⬝ᵥ (M *ᵥ v) - (H *ᵥ v) ⬝ᵥ (M *ᵥ (H *ᵥ v)) := by
  have h₀ : v ⬝ᵥ (M *ᵥ (H *ᵥ v)) = (H *ᵥ v) ⬝ᵥ (M *ᵥ v) := by
    rw [form,hm,dotProduct_comm]
  rw [form,transpose_add,transpose_one,h.1,sub_mulVec,add_mulVec,one_mulVec,
    Matrix.mulVec_sub,add_dotProduct,dotProduct_sub,dotProduct_sub,h₀]
  ring

theorem Chart.expands (ha : Chart f a B h) (he : Project H)
    (hz : residual f a B x H * (1-R) = 0) :
    Expands a x R (side f B x H R) := by
  intro i v
  let u := (1-R) *ᵥ v
  let w := a i-a x
  have hr : (H *ᵥ w) ⬝ᵥ (slice f B x u *ᵥ (H *ᵥ w)) = 0 := by
    rw [← residual_dot]
    change (residual f a B x H *ᵥ ((1-R) *ᵥ v)) i = _
    rw [mulVec_mulVec,hz,zero_mulVec]
    rfl
  have h₀ : (fun j => (side f B x H R j *ᵥ v) ⬝ᵥ w) =
      (-1/2:ℝ) • ((1+H) *ᵥ (slice f B x u *ᵥ ((1-H) *ᵥ w))) :=
    funext (fun j => act he v w j)
  rw [h₀,dotProduct_smul,smul_eq_mul,polar he (symm _ _ _ _),hr,ha.split x i u]
  unfold u
  rw [sub_mulVec,one_mulVec,sub_dotProduct]
  ring

end LogRank.BlockMoment
