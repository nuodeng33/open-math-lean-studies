module

public import StructureCompetition.PencilSelection.Moving

/-!
# The first two product-space quotients

In the explicit flag the quartic is X⁴. On nearby programs the
quadratic direction stays X². Its square differs from an old
readout only in row X³, which the final eliminant does not use.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology ThreeShared
open scoped Polynomial
noncomputable section

def Data.lowBlock (D : Data) (R : Reg) : Table :=
  ⟨R,[D.q*X^2,D.q*X,X^3]⟩

def Data.tiny (D : Data) := D.lowBlock D.u

def Data.middle (D : Data) : Table :=
  ⟨D.v,[D.h*D.h,D.h*X^2,D.h*X,D.q*X^2,D.q*X,X^3]⟩

variable {S : Reg} {U : ℕ → Reg} {B : ℕ → Data} {D : Data}
  {ds : List ℕ}

theorem Near.lowFit (hb : Near B) (h : Tracked U S ds)
    (h₃ : 3 ∉ ds) (h₅ : 5 ∉ ds) (h₆ : 6 ∉ ds) :
    Fitted (fun n => (B n).lowBlock (U n)) (origin.lowBlock S) (6::5::3::ds) := by
  have h₁ := (fitted_base h).step (limit_const (X^3)) (natDegree_X_pow 3) (by decide) h₃
  have hd : (origin.q*X).natDegree = 5 := by
    rw [origin_q,show (X^4*X:ℝ[X]) = X^5 by ring,natDegree_X_pow]
  have hd' : (origin.q*X^2).natDegree = 6 := by
    rw [origin_q,show (X^4*X^2:ℝ[X]) = X^6 by ring,natDegree_X_pow]
  have h₂ := h₁.step (hb.quartic.mul (limit_const X)) hd (by decide) (by simp [h₅])
  exact h₂.step (hb.quartic.mul (limit_const (X^2))) hd' (by decide) (by simp [h₆])

theorem Near.tinyFit (hb : Near B) :
    Fitted (fun n => (B n).tiny) origin.tiny [6,5,3,8,4,2,1,0] :=
  hb.lowFit hb.track_u (by decide) (by decide) (by decide)

theorem Near.middleFit (hb : Near B) :
    Fitted (fun n => (B n).middle) origin.middle [16,10,9,6,5,3,12,8,4,2,1,0] := by
  have h := hb.lowFit hb.track_v (by decide) (by decide) (by decide)
  have h₁ : (H*X).natDegree = 9 := by rw [natDegree_mul_X,degree_H]; exact (monic_H P).ne_zero
  have h₂ : (H*X^2).natDegree = 10 := by rw [natDegree_mul_X_pow,degree_H]; exact (monic_H P).ne_zero
  have h₃ : (H*H).natDegree = 16 := by
    rw [(monic_H P).natDegree_mul (monic_H P),degree_H]
  have hi := h.step (hb.octic.mul (limit_const X)) h₁ (by decide) (by decide)
  have hj := hi.step (hb.octic.mul (limit_const (X^2))) h₂ (by decide) (by decide)
  exact hj.step (hb.octic.mul hb.octic) h₃ (by decide) (by decide)

lemma low_le (D : Data) {R Z : Reg} (h : R ≤ Z) (he : D.e*D.e ≤ Z) :
    (D.lowBlock R).space ≤ Z := by
  have hx : (X^3:ℝ[X]) ∈ D.e*D.e := by
    rw [show (X^3:ℝ[X]) = X^2*X by ring]
    exact mul_mem_mul (D_S _) (D_X _)
  exact augment_le (augment_le (augment_le h (he hx))
    (he (mul_mem_mul (D_Q _) (D_X _)))) (he (mul_mem_mul (D_Q _) (D_S _)))

theorem Valid.tiny_le (h : Valid D) : D.tiny.space ≤ D.e*D.e :=
  low_le D h.u_le le_rfl

theorem Valid.middle_le (h : Valid D) : D.middle.space ≤ D.u*D.u :=
  augment_le (augment_le (augment_le (low_le D h.v_le (square_mono (e_u D)))
    (mul_mem_mul (D_H D) (e_u D (D_X D)))) (mul_mem_mul (D_H D) (e_u D (D_S D))))
      (mul_mem_mul (D_H D) (D_H D))

theorem Near.tiny_eq (hb : Near B) :
    ∀ᶠ n in atTop, (B n).tiny.space = (B n).e*(B n).e :=
  hb.tinyFit.track.eq (Eventually.of_forall fun _ => drift_square_size _)
    (hb.valid.mono fun _ h => h.tiny_le)

theorem Near.middle_eq (hb : Near B) :
    ∀ᶠ n in atTop, (B n).middle.space = (B n).u*(B n).u :=
  hb.middleFit.track.eq (hb.valid.mono fun _ h => h.u_size)
    (hb.valid.mono fun _ h => h.middle_le)

end
end StructureCompetition.PencilSelection
