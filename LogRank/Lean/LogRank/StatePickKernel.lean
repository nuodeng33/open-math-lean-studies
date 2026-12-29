module

public import LogRank.StatePickGram
public import LogRank.TraceCoverTail

/-! A finite part of the kernel need only approximate its diagonal with constant accuracy, subject to positive semidefinite domination. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.StatePick

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real BinaryGrowth
variable {t c e : ℝ} [Fintype X] [Fintype Y] [Fintype Z]

open Abundant
variable {a p j : ℕ} {f : X → Y → Bool} {z : Matrix X Z ℝ} {S T U : Finset X}

variable {P : X → Finset Y} {K L : Matrix X X ℝ}

theorem root (h : K.PosSemidef) :
    ∃ B : Matrix X X ℝ, B*Bᵀ = K ∧ B.rank = K.rank := by
  obtain ⟨B,hb,he⟩ := root_exists h
  have hv : B*Bᵀ=K := by rw [sym hb,he]
  refine ⟨B,hv,?_⟩
  simpa only [conjTranspose_eq_transpose_of_trivial,hv] using (rank_self_mul_conjTranspose B).symm

omit [Fintype Y] in
theorem of_kernel (hk : K.PosSemidef) (hl : L.PosSemidef) (ht : (K-L).PosSemidef)
    (hd : ∀ i, K i i = 1) (he : ∀ i, 32*(K-L) i i ≤ 1)
    (hr : L.rank ≤ 2^h) (hc : 1 ≤ 4*c)
    (hp : ∀ x y, y ∈ P x → Separates K x (fun i => signedBit (f i y)) c) :
    ∃ z : Matrix X X ℝ, (∀ i, z i ⬝ᵥ z i ≤ 1) ∧ z.rank ≤ 2^h ∧ Tests f z P 2 := by
  obtain ⟨B,hb,hb'⟩ := root hl
  obtain ⟨C,hw,_⟩ := root ht
  have h₀ : B*Bᵀ + C*Cᵀ = K := by rw [hb,hw]; abel
  refine ⟨B,fun i => ?_,hb'.le.trans hr,gram h₀ (by norm_num) (fun i => ?_) ?_⟩
  · have hu : B i ⬝ᵥ B i + C i ⬝ᵥ C i = 1 := by
      change (B*Bᵀ + C*Cᵀ) i i = _
      rw [h₀,hd]
    linarith only [hu,nn (C i)]
  · rw [hw]
    linarith only [he i]
  intro x y hh
  have h' : 0 < c := by linarith
  obtain ⟨v,hv,hy,hf⟩ := (separates_iff hk (hd x) h').mp (hp x y hh)
  refine ⟨v,?_,hv,fun i hi => hy i (fun he => hi ((signed_inj _ _).mp he))⟩
  by_contra! hn
  linarith only [hf,hc,mul_pos h' (sub_pos.mpr hn)]

end LogRank.StatePick
