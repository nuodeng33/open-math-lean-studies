module

public import LogRank.MicaPotential

/-! An unsuppressed direction increases the joint potential by a fixed amount. Other spectral times never decrease. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Mica

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square
variable {I H J T X : Type} [Fintype I] [Fintype H] [Fintype J] [Fintype T]
    {A B C D P Q : Matrix I I ℝ} {U : Matrix I H ℝ} {V : Matrix I J ℝ}
    {v w : I → ℝ} {n m d k : ℕ} {a b c t R ε : ℝ}
variable {W : X → Matrix I H ℝ} {dir : X → I → ℝ} {p : Packet I}
    {old F G : T → Matrix I I ℝ} {τ : T → ℝ} {N : ℕ} {B₀ : ℝ} {z : Fin n → X}

structure Detects (W : X → Matrix I H ℝ) (dir : X → I → ℝ) : Prop where
  unit : ∀ u, en (dir u) ≤ 1
  covers : ∀ u x, (dir u ⬝ᵥ x)^2 ≤ en ((W u)ᵀ *ᵥ x)

def Resolves (p : Packet I) (dir : X → I → ℝ) (d : ℕ) (ε r b : ℝ)
    (τ : T → ℝ) (old F : T → Matrix I I ℝ) :=
  ∀ j u, r * response d p (old j + F j) (dir u - F j *ᵥ dir u) ≤
    4 * b * τ j * score d ε p (old j + F j)

theorem rise (hε : 0 < ε) (ho : Fixed old) (hd : Detects W dir)
    (hf : Fits (slab W z a) τ F) (ha : ∀ j, a^2 ≤ τ j)
    (hN : 0 < (N:ℝ)) (hb : 0 ≤ b) (hB : 2*b ≤ (N:ℝ))
    (h : ¬ Resolves p dir d ε ((N:ℝ)*a^2) b τ old F) :
    ∃ u G, Fits (slab W (Fin.cons u z) a) τ G ∧
      potential d ε p old F + b/(N:ℝ) ≤ potential d ε p old G := by
  unfold Resolves at h
  push Not at h
  obtain ⟨j,u,hj⟩ := h
  obtain ⟨G,hg⟩ := filters (slab W (Fin.cons u z) a) (fun i => (hf i).pos)
  let w := fun i => dir u - F i *ᵥ dir u
  have hu (i) : 0 ≤ a^2/(2*τ i) := div_nonneg (sq_nonneg _) (mul_nonneg zero_le_two (hf i).pos.le)
  have hs (i) : (old i + G i - (old i + F i) -
      (a^2/(2*τ i)) • vecMulVec (w i) (w i)).PosSemidef := by
    rw [add_sub_add_left_eq_sub]
    exact shift (hf i) (hg i) (sq_nonneg a) (ha i) (hd.unit u)
      (slab_increment W z a u (hd.covers u))
  have hpos (i) := (ho.pos i).add (hf.fixed.pos i)
  have hpos' (i) := (ho.pos i).add (hg.fixed.pos i)
  refine ⟨u,G,hg,toll_sum (f := fun i => score d ε p (old i + F i))
    (g := fun i => score d ε p (old i + G i)) j
    (fun i => hε.trans_le (score_lower (hpos i) _ _ _)) (div_nonneg hb hN.le) ?_ ?_
    (gain_toll hN (hf j).pos hj.le
      (score_gain (hpos j) (hpos' j) (hu j) (hs j) _ _ _)) ε⟩
  · rwa [← mul_div_assoc,div_le_iff₀ hN,one_mul]
  intro i
  have hv : (vecMulVec (w i) (w i)).PosSemidef := by
    simpa using posSemidef_vecMulVec_self_star (w i)
  have hle := (hs i).add (hv.smul (hu i))
  rw [sub_add_cancel] at hle
  exact score_mono (hpos i) (hpos' i) hle _ _ _

end LogRank.Mica
