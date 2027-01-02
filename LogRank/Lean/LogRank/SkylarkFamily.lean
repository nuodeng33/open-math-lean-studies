module

public import LogRank.SkylarkAssemble
public import LogRank.Amber
public import LogRank.Cinder

/-! The cost depends on the energy of the chosen matrix, with no factor from a right inverse or the ambient alphabet. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Skylark

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Square.Fast Square.Fast.Sobolev Fold
variable {Z V I : Type} [Fintype Z] [Fintype V] [Fintype I] {d s k m j n N : ℕ}
    {P H A B C : Op Z d} {f u v x a : Coef Z d} {L η ξ b r : ℝ}


open Amber (old tag marks)

def amplitude (d : ℕ) (M : ℝ) := 4*√(((d:ℝ)+1)*max 1 M)

theorem amplitude_sq (d : ℕ) (M : ℝ) :
    amplitude d M ^ 2 = 16*((d:ℝ)+1)*max 1 M := by
  rw [amplitude,mul_pow,Real.sq_sqrt (by positivity)]
  ring

theorem amplitude_large (d : ℕ) (M : ℝ) : 1 ≤ amplitude d M := by
  apply le_of_sq_le_sq _ (by unfold amplitude; positivity)
  rw [amplitude_sq,one_pow]
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num)
      (le_add_of_nonneg_left (Nat.cast_nonneg _))) (le_max_left _ _)

theorem family (hf : Jade.Input m k L η ξ f P)
    (he : kernel u * C = H) (hh : Contractive H)
    (hp : ∀ x, en (H *ᵥ x) ≤ 1 →
      let v := down Z d *ᵥ (H *ᵥ x)
      Jade.Target P η v ∧ v (empty Z d) = 0)
    (hs : 1 ≤ s) (hd : s ≤ d) :
    L^(2*s) * en (read (down Z d * H) f s) ≤
      160^s * (64*amplitude d (Angle.mass H)) * Jade.scale d ξ := by
  obtain ⟨a,B,ha,heq,hm,ht,hz,hc,hl⟩ := Cinder.split he hh hp
  obtain ⟨hv,h₀⟩ := hp a ((hh a).trans ha)
  have ht' : ∀ w : Key Z d, w.val.length = d → ∀ i, B w i = 0 := fun w h i => ht w i h
  let b := amplitude d (Angle.mass H)
  have hb : 16*((d:ℝ)+1)*Angle.mass B ≤ b^2 := by
    unfold b
    rw [amplitude_sq]
    exact mul_le_mul_of_nonneg_left (hm.trans (le_max_right _ _)) (by positivity)
  refine assemble (B := B) hf ha hh ?_ hv h₀ (amplitude_large _ _) (Amber.marks_empty B)
    ((Amber.marks_mass B).trans hb) (Amber.marks_central hc) (Amber.marks_pull B) ?_ ?_ hs hd
  · rwa [mulVec_mulVec,Sobolev.left,one_mulVec]
  · ext w i
    exact (congrFun (multiply_signs hf.length_pos (kernel (marks B)) i) w).trans
      (congrFun (Amber.marks_kernel hf.length_pos hz ht' i) w)
  apply loss
  apply (Amber.marks_cost ht' hl).weaken
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply le_trans _ hb
  rw [mul_assoc (16:ℝ)]
  exact le_mul_of_one_le_left (mul_nonneg (by positivity) (Angle.mass_nn B)) (by norm_num)

end LogRank.Skylark
