module

public import LogRank.BlockFourthResidual

/-! A per-restriction fourth-moment bound gives a deterministic protocol, with arbitrary exceptions in a small matrix space. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.BlockFourth

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real BlockTilt BlockQuad BlockComm BlockMoment PairLaw
variable {s t l α β ρ γ : ℝ}

variable [Fintype I] [Fintype Y]
  {f : X → Y → Bool} {a : X → I → ℝ} {B : Y → I → ℝ} {x : X}
variable [Fintype J] {E : J → Matrix I I ℝ} {H : Matrix I I ℝ}

theorem Fourth.fits [Fintype X] (hf : Fourth B E k) (ha : Chart f a B h)
    (hk : (Fintype.card J)^2 ≤ k) (x : X) : Fits f a B x k := by
  let U := Matrix.of (fun i j => direction f B x (E j) i)
  obtain ⟨V,hs,he⟩ := Angle.projection U
  have hp : Project (U*V) := ⟨hs,by rw [← Matrix.mul_assoc,he]⟩
  refine ⟨U*V,hp,hf.low ha hp ?_,(residual_rank U V).trans hk⟩
  intro j
  exact congrArg (fun M : Matrix I J ℝ => M.col j) he

variable [Fintype X]

def Witness (f : X → Y → Bool) (h k : ℕ) : Prop :=
  ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J)
    (a : X → I → ℝ) (B : Y → I → ℝ) (E : J → Matrix I I ℝ),
    Chart f a B h ∧ Fourth B E k ∧ (Fintype.card J)^2 ≤ k

omit [Fintype I] [Fintype J] in
theorem Witness.pass (hf : Witness f h k) : Pass f h k 0 := by
  obtain ⟨I,J,_,_,a,B,E,ha,he,hk⟩ := hf
  refine ⟨I,inferInstance,a,B,ha,?_⟩
  rw [filter_true_of_mem fun i _ => he.fits ha hk i,card_univ,pow_zero,one_mul]

omit [Fintype I] [Fintype J] in
theorem protocol (hr : (commMatrix f).rank ≤ r) (hk : 0 < k)
    (ha : ∀ {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
      (l : I ↪ X) (e : J ↪ Y), let g := fun i j => f (l i) (e j)
      Witness g h k ∨ Witness (Function.swap g) h k) :
    detCommComplexity f ≤ BlockComm.bound r h k 0 :=
  BlockMoment.protocol hr hk fun l e => (ha l e).imp Witness.pass Witness.pass

end LogRank.BlockFourth
