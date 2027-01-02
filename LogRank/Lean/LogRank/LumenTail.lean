module

public import LogRank.LumenSection

/-! A low retained-energy tail gives decompositions for independent sample pairs. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Lumen

open Finset Real
open scoped Classical
open Matrix Jet Moment Compression
variable {d t q : ℕ}

variable {H L I Z Y : Type} [Fintype H] [Fintype L] [Fintype I] [Fintype Z]
    {Q : Matrix Z (H × L) ℝ} {S : Matrix L I ℝ} {A : Y → Matrix H I ℝ}
    {U V : Finset Y}

theorem section_tail (hR : MatchScale.Room d 0 t)
    (h : Regular ((t:ℝ)^(4*d+8*q+4)) (fun i => flat (A i)) U)
    (hS : Contractive Sᵀ) (hV : V ⊆ U)
    (P : ∀ i : V, Principal (A i * Sᵀ) ((t^d:ℕ):ℝ)⁻¹)
    {w : L → ℝ}
    (hp : avg U (fun i => probe Q (A i) w) ≤ ((t:ℝ)^(4*d+30))⁻¹) :
    (∑ i : V, if ¬ Split Q d t q (P i).v w then (1:ℝ) else 0) ≤
      U.card * exp (-(t:ℝ)^(2*d+2*q+3)) := by
  have ht : 0 < (t:ℝ) := by exact_mod_cast hR.pos
  have hl := strength_pos hR q
  obtain ⟨G,hG⟩ := shrink_exists (sectionAt Q w)ᵀ (sq_pos_of_pos hl)
  let T := cascade (strength d t q) (sectionAt Q w) G
  have hg : Contractive T := cascade_short hl hG
  let f (i : Y) := test (stack T I) (flat (A i))
  have hm : strength d t q ^ 2 * avg U f ≤ avg U (fun i => probe Q (A i) w) := by
    rw [← avg_mul]
    exact avg_mono fun i _ => cascade_probe hl hG (A i)
  have hb := level hR (hm.trans hp)
  have hc : Controlled ((t:ℝ)^(4*d+8*q+4)) U f :=
    h.controlled (by positivity) (hg.stack I)
  have hd := hc.tail h.1 _ hb
  let g (i : Y) := if (t:ℝ)^(2*d+4*q+4) < (t:ℝ)^(4*d+8*q+4) * f i then (1:ℝ) else 0
  change avg U g ≤ exp (-(t:ℝ)^(2*d+2*q+3)) at hd
  have hu := mul_le_mul_of_nonneg_left hd (card_real h.1).le
  rw [avg_times h.1] at hu
  apply le_trans _ hu
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hV (fun i _ _ => by
    change 0 ≤ g i
    unfold g
    split <;> norm_num))
  rw [← sum_coe_sort V g]
  apply sum_le_sum
  intro i _
  unfold g
  split
  · rename_i hbad
    have hx : (t:ℝ)^(2*d+4*q+4) < (t:ℝ)^(4*d+8*q+4) * f i :=
      lt_of_not_ge fun hle => hbad (section_split hR hG (P i) hS hle)
    rw [ite_eq_left hx]
  split <;> norm_num

end LogRank.Lumen
