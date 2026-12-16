import ParityGeneralAlignment
import ParityGeneralOrigin
/-! # The tie geometry is controlled by an actual displacement, not a no-ties rule -/
noncomputable section
namespace MAIS.CoinLine.ParityGeneral
open Mixed Finset Filter Real Set
open scoped Topology
open Parity (State a u sep dominated_increment convergence_of_increment sign_persistence)

variable {L : ℕ} {ε : ℝ}


abbrev hR (L : ℕ) : ℝ := ceiling L
def normal (L : ℕ) (lm : ℝ) : Hidden := (-hR L,1,lm)
def den (L : ℕ) (l : ℝ) := 1+(hR L)^2+l
def coeffA (L : ℕ) (l : ℝ) (P C : ℝ) := (1+hR L*(P+C)+l)/(den L l)
def coeffF (L : ℕ) (l : ℝ) := (1+(hR L)^2+l^2)/(den L l)
def coeffN (L : ℕ) (l C : ℝ) := C*(1-l)/(den L l)
def dot (V : Hidden) (P C : ℝ) : ℝ := gate V (P,C)
def residue (L : ℕ) (l : ℝ) (U : Hidden) : ℝ := plane (normal L l) U

theorem den_pos (hL : 8 ≤ L) {l : ℝ} (hl : -1/2 < l) : 0 < den L l := by
  unfold den
  nlinarith only [hl,sq_nonneg (hR L)]

theorem coeffs (hL : 8 ≤ L) {l : ℝ} (hl : -1/2 < l)
    (i : Datum L) : 0 < coeffA L l (p i) (c i) ∧ 0 < coeffF L l := by
  have hd := den_pos hL hl
  unfold coeffA coeffF
  constructor <;> apply div_pos _ hd
  · linarith only [hl,mul_nonneg (Nat.cast_nonneg (ceiling L))
          (add_nonneg (Nat.cast_nonneg (α:=ℝ) (p i)) (Nat.cast_nonneg (c i)))]
  · positivity

theorem gate_repr {l P C : ℝ} (hL : 8 ≤ L) (hl : -1/2 < l)
    (ht : P+l*C=hR L) (V : Hidden) :
    dot V P C = coeffA L l P C*dot V (hR L) 0 + C*coeffF L l*sep V +
       coeffN L l C*residue L l V := by
  rw [show P = hR L-l*C by linarith]
  unfold dot gate coeffA coeffF coeffN residue plane normal sep
  field_simp [(den_pos hL hl).ne']
  unfold den
  ring

theorem represent_limit {U : Hidden} (hp : gate U (probe L) = 0)
    (ht : ∃ i : Datum L, g U i = 0) (hn : U ≠ 0) :
    ∃ l, U.2.1 ≠ 0 ∧ U.1 = -hR L*U.2.1 ∧ U.2.2 = l*U.2.1 := by
  have he : U.1 = -hR L*U.2.1 := by
    rw [probe_pair] at hp
    unfold gate at hp
    dsimp at hp
    linarith only [hp]
  have hv : U.2.1 ≠ 0 := by
    intro h0
    obtain ⟨i,hi⟩ := ht
    have hc : 0 < (c i : ℝ) := by exact_mod_cast (encoded i).2.1
    have hu : U.1 = 0 := by rw [he,h0,mul_zero]
    simp only [g,gate,x,hu,h0,zero_mul,add_zero,zero_add] at hi
    exact hn (Prod.ext hu (Prod.ext h0 ((mul_eq_zero.mp hi).resolve_right hc.ne')))
  exact ⟨U.2.2/U.2.1,hv,he,(div_mul_cancel₀ _ hv).symm⟩

theorem strict_distance (hp : Epsilon ε) {η : ℝ} (hη : 0 < η)
    {Y : ℕ → State} (hy : motion L ε η Y) {U : Hidden}
    (ha : ∀ n, 0 < a (Y n)) (hl : ∀ n, (live L (u (Y n))).Nonempty)
    (hu : Tendsto (fun n => u (Y n)) atTop (𝓝 U)) (n : ℕ) :
    0 < sep U-ts Y n := by
  have ht : Tendsto (ts Y) atTop (𝓝 (sep U)) :=
    hu.snd_nhds.snd_nhds.sub hu.snd_nhds.fst_nhds
  have hge : ts Y (n+1) ≤ sep U := by
    apply ge_of_tendsto ht
    filter_upwards [eventually_ge_atTop (n+1)] with k hk
    exact increasing_sep hp hη hy ha hk
  have hi : ts Y (n+1) - ts Y n = η*a (Y n)*diss L ε (Y n) := by
    unfold ts
    rw [hy n,sep_step,add_sub_cancel_left]
  linarith only [hi,hge,mul_pos (mul_pos hη (ha n)) (diss_pos hp (hl n))]

theorem late_ties_off (hL : 8 ≤ L) (hp : Epsilon ε) {η : ℝ} (hη : 0 < η)
    {Y : ℕ → State} (hy : motion L ε η Y) {U : Hidden} {l : ℝ} (hlm : -1/2 < l)
    (h₀ : U.1 = -hR L*U.2.1) (h₁ : U.2.2 = l*U.2.1) (h₂ : U.2.1 ≠ 0)
    (ha : ∀ n, 0 < a (Y n)) (hl : ∀ n, (live L (u (Y n))).Nonempty)
    (hz : Tendsto (fun n => a (Y n)) atTop (𝓝 0))
    (hu : Tendsto (fun n => u (Y n)) atTop (𝓝 U)) :
    ∀ᶠ n in atTop, w L (Y n) ≤ 0 → live L (u (Y n)) = live L U := by
  have hd : 0 < L := by omega
  have hf (i : Datum L) (he : g U i = 0) : ∀ᶠ n in atTop, w L (Y n) ≤ 0 → g (u (Y n)) i < 0 := by
    have ht : (p i:ℝ)+l*c i=hR L := by
      simp only [g,gate,x,h₀,h₁] at he
      exact (mul_eq_zero.mp (show U.2.1*((p i:ℝ)+l*c i-hR L)=0 by linear_combination he)).resolve_left h₂ |> sub_eq_zero.mp
    have hh : ∀ V, plane U V = U.2.1*residue L l V := by
      intro V; rw [residue]; unfold plane normal; rw [h₀,h₁];ring
    have hc : 0 < (c i:ℝ)*coeffF L l := mul_pos (by exact_mod_cast (encoded i).2.1) (coeffs hL hlm i).2
    let γ := (c i:ℝ)*coeffF L l / (2*(|coeffN L l (c i)|+1)) * |U.2.1|
    have hγ : 0 < γ := by unfold γ; positivity
    filter_upwards [finite_alignment hp hd hη hy ha hl hz hu γ hγ] with n hn hw
    let V : Hidden := ((u (Y n)).1-U.1,(u (Y n)).2.1-U.2.1,(u (Y n)).2.2-U.2.2)
    have hV : plane U (u (Y n))-plane U U = U.2.1*residue L l V := by
      rw [←hh]
      unfold V plane
      ring
    rw [hV,abs_mul] at hn
    have hRes : |residue L l V| ≤ (c i:ℝ)*coeffF L l /(2*(|coeffN L l (c i)|+1))*(sep U-ts Y n) := by
      apply (mul_le_mul_iff_right₀ (abs_pos.mpr h₂)).mp
      unfold γ at hn
      linarith only [hn]
    have heq : g (u (Y n)) i = coeffA L l (p i) (c i)*w L (Y n) -
        (c i:ℝ)*coeffF L l*(sep U-ts Y n) + coeffN L l (c i)*residue L l V := by
      have hk := gate_repr hL hlm ht V
      have hwU : U.1 + U.2.1*(hR L) = 0 := by rw [h₀];ring
      unfold g gate x at he
      unfold V dot sep at hk
      unfold V w sep ts g x
      simp only [probe_pair,gate,sep,mul_zero,add_zero] at hk ⊢
      linear_combination hk+he-coeffA L l (p i) (c i)*hwU
    rw [heq]
    have hD := strict_distance hp hη hy ha hl hu n
    have hl₁ := mul_nonpos_of_nonneg_of_nonpos (coeffs hL hlm i).1.le hw
    have hl₂ := (le_abs_self (coeffN L l (c i)*residue L l V)).trans
      ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_left hRes (abs_nonneg _)))
    have hl₃ : |coeffN L l (c i)| * ((c i:ℝ)*coeffF L l/(2*(|coeffN L l (c i)|+1))) ≤
        (c i:ℝ)*coeffF L l/2 := by
      rw [←mul_div_assoc]
      apply (div_le_iff₀ (show 0 < 2*(|coeffN L l (c i)|+1) by positivity)).mpr
      linarith only [hc]
    linarith only [hl₁,hl₂,mul_le_mul_of_nonneg_right hl₃ hD.le, mul_pos hc hD]
  have hs (i : Datum L) : ∀ᶠ n in atTop, w L (Y n) ≤ 0 →
      (i ∈ live L (u (Y n)) ↔ i ∈ live L U) := by
    by_cases he : g U i = 0
    · filter_upwards [hf i he] with n hn hw
      rw [mem_live,mem_live,he]
      exact iff_of_false (hn hw).not_gt (lt_irrefl _)
    · exact (visible hu).mono fun n hn _ => hn i he
  filter_upwards [eventually_all.mpr hs] with n hn hw
  exact Finset.ext fun i => hn i hw

#print axioms late_ties_off


end MAIS.CoinLine.ParityGeneral
