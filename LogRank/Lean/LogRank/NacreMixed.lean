module

public import LogRank.NacreCharge
public import LogRank.NacreCold
public import LogRank.LumenBase
public import LogRank.FrostMixed

/-! A single regularized detector handles all independent inputs admitting a split. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Nacre

open Finset Real
open scoped Classical
open Matrix Jet Moment Compression MatchScale
variable {d q h t a b e u : ℕ}

variable {H L Z : Type} [Fintype H] [Fintype L] [Fintype Z]
    {Q : Matrix Z (H × L) ℝ}
    {P : Matrix (Frost.Words H L d a) (Frost.Words H L d a) ℝ}
    {x y v : H → ℝ} {w : L → ℝ}

theorem subset_bound (hQ : Contractive Q) (hp : Quartz.Smooth Q d t h a P)
    (hd : 16 ≤ d) (hl : 256*h ≤ length d) (hqd : q ≤ d)
    (ht : 1 ≤ (t:ℝ)) (hw : en w = 1)
    (hx : en x ≤ 1) (hy : en y ≤ 1/(t:ℝ)^(4*q))
    (hq : en (Q *ᵥ pair x w) ≤ 1/(t:ℝ)^(2*d+12))
    (T : Finset (Fin (length d*(d*a)))) :
    en (P *ᵥ Frost.mixed x y w T) ≤ 2^((d+1)*(h*a)+1) * (1/(t:ℝ)^(4*q*(h*a))) := by
  unfold Quartz.Smooth at hp
  rcases le_total (h*a) T.card with hj|hj
  · exact (hp.short _).trans ((Frost.mix_mass hx hy hw T).trans (hot_cost hj ht _))
  apply le_of_mul_le_mul_left _ hp.pos
  have hh := hp.output (Frost.mixed x y w T)
  rw [transpose_transpose,Quartz.detector] at hh
  have he (k : ℕ) : 1/(t:ℝ)^k ≤ 1 := div_le_self zero_le_one (one_le_pow₀ ht)
  have hu := Frost.mix_test hQ hx (hy.trans (he _)) hw hq (he _)
    (Quartz.active d h a) (d*(h*a)) T
  rw [Quartz.active_card hd hl] at hu
  exact hh.trans (hu.trans (cold_cost hd hqd hj ht _))

theorem split_bound (hQ : Contractive Q) (hp : Quartz.Smooth Q d t h a P)
    (hR : Room d e b) (hb : b = t^(q*u)) (hh : h = 8*d*u)
    (hl : 256*h ≤ length d) (hqd : q ≤ d) (ht : 1 ≤ (t:ℝ)) (ha : 0 < a)
    (hw : en w = 1) (hs : Lumen.Split Q d t q v w) :
    en (P *ᵥ Match.pure v w (length d*(d*a))) ≤ 1/(b:ℝ)^(27*(d*a)) := by
  obtain ⟨x,y,rfl,hx,hy,hq⟩ := hs
  have hv := Match.mass_sum_le univ
    (fun T : Finset (Fin (length d*(d*a))) => P *ᵥ Frost.mixed x y w T)
    (fun T _ => subset_bound hQ hp hR.order hl hqd ht hw hx hy hq T)
  rw [card_univ,Fintype.card_finset,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat] at hv
  rw [Frost.mix_sum,mulVec_sum]
  simp only [← Finset.sum_apply] at hv
  exact hv.trans (mix_charge hR hb hh hl ha)

end LogRank.Nacre
