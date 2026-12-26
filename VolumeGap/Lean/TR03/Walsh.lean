module

public import TR03.WalshMass
public import TR03.Shift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A single ordered Walsh rotation and a common shift work for all selections.
The shift can vanish when the mass is concentrated in the first row. -/
@[expose] public section
set_option autoImplicit false
noncomputable section

namespace TR03
open Finset
theorem Flat.PairFloor.noise_bound {γ κ ν : Type*} [Fintype γ] [DecidableEq γ]
    {z : γ} {W : Flat z} {v : Space γ κ ν → ℝ} {a : ℝ} (h : W.PairFloor v a)
    (g : κ) (u w : γ) :
    2*a ≤ Flat.contrast z v g + W.noise v u w g := by
  have ht := mul_le_mul_of_nonneg_left (h g u w) (by norm_num : (0:ℝ) ≤ 2)
  refine ht.trans (le_of_eq ?_)
  rw [mul_sum,Flat.contrast,Flat.noise,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have he := mul_self_eq_mul_self_iff.mp ((W.square i u).trans (W.square i w).symm)
  by_cases hu : W.entry i u = W.entry i w
  · rw [ite_eq_left hu,hu,mul_assoc,W.square,mul_one,two_mul]
  rw [ite_eq_right hu,he.resolve_left hu,mul_assoc,neg_mul,W.square]
  ring

variable {n t b d k : ℕ} {l : Fin n → ℝ}

/-- Every spectral value outside row zero lies below each core value. -/
theorem walsh_top_order {p : ℕ} (l : Fin n → ℝ) (hn : (t+1)*p+b=n)
    {i : Fin n} (hi : i ∈ (univ.map (Walsh.topEmbedding (arrange l hn) 0))ᶜ)
    (j : Fin p) : l i ≤ l (arrange l hn (.inl (0,j))) := by
  obtain ⟨x,rfl⟩ := (arrange l hn).surjective i
  refine order_arrange l hn _ _ ?_
  rcases x with ⟨u,g⟩ | a
  · have hu : u ≠ 0 := by
      intro h
      subst u
      exact (mem_compl.mp hi) (mem_map.mpr ⟨g,mem_univ _,rfl⟩)
    have hp := Nat.mul_le_mul_left p (show 1 ≤ u.val from Nat.one_le_iff_ne_zero.mpr
      (fun h => hu (Fin.ext h)))
    change j.val + p * 0 ≤ g.val + p*u.val
    rw [Nat.mul_zero]
    omega
  change j.val + p * 0 ≤ (t+1)*p + a.val
  rw [Nat.mul_zero,add_mul,one_mul]
  omega

/-- Data for the sorted covariance comparison, with the tail written
explicitly as the complement of the top-coordinate embedding. -/
theorem walsh_arrangement (hl : Positive l) (hk : 2 ≤ k)
    (hn : (t+1)*(2*k)+b=n) (hd : t+1=2^d) (hb : b ≤ (t+1)*(2*k)) :
    ∃ (W : Flat (0 : Fin (t+1))) (a : ℝ), 0 ≤ a ∧
      W.PairFloor (l ∘ arrange l hn) a ∧
      6*(k:ℝ)*a ≤ (∑ i ∈ (univ.map (Walsh.topEmbedding (arrange l hn) 0))ᶜ, l i) ∧
      ∀ j : Fin (2*k), l (arrange l hn (.inl (0,j))) +
        (∑ i ∈ (univ.map (Walsh.topEmbedding (arrange l hn) 0))ᶜ, l i)/(k:ℝ) ≤
        13*(l (arrange l hn (.inl (0,j)))+a) := by
  let e := arrange l hn
  let v := l ∘ e
  let g : Fin (2*k) := ⟨2*k-1,by omega⟩
  let a := max 0 (mass v g/3 - v (.inl (0,g)))
  have hv : Positive v := fun i => hl (e i)
  have hmin (i : Fin (t+1)) (j : Fin (2*k)) : v (.inl (i,g)) ≤ v (.inl (i,j)) := by
    refine order_arrange l hn _ _ ?_
    change j.val + (2*k)*i.val ≤ g.val + (2*k)*i.val
    dsimp only [g]; omega
  have hmono : Antitone (fun i => v (.inl (i,g))) := by
    intro i j hij
    refine order_arrange l hn _ _ ?_
    change g.val + (2*k)*i.val ≤ g.val + (2*k)*j.val
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hij) _
  obtain ⟨W,hW⟩ := Walsh.exists_ordered hd
  refine ⟨W,a,le_max_left _ _,Walsh.floor_of_column hv hmono hmin hW,?_⟩
  obtain ⟨c,hc,hc₁,hc₂,hc₃⟩ := arrangement hl (by omega : 0<2*k) hn
  have hN : Fintype.card (Fin b) ≤ Fintype.card (Fin (t+1)) * Fintype.card (Fin (2*k)) := by
    simpa only [Fintype.card_fin] using hb
  obtain ⟨hlo,hhi⟩ := Walsh.tail_bounds (e := e) (z := 0) hl hN hc.le
    (Walsh.lower_contrast hv hmin) hc₂ hc₃
  simp only [Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat] at hlo hhi
  constructor
  · change 6*(k:ℝ)*a ≤ ∑ i ∈ (univ.map (Walsh.topEmbedding e 0))ᶜ, l i
    calc
      _ = (2*(k:ℝ))*(3*a) := by ring
      _ ≤ _ := hlo
  intro j
  have hk' : (0:ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hdiv : (∑ i ∈ (univ.map (Walsh.topEmbedding e 0))ᶜ, l i)/(k:ℝ) ≤ 4*c := by
    rw [div_le_iff₀ hk']
    linarith only [hhi]
  have hlower : mass v g/3 - v (.inl (0,g)) ≤ a := le_max_right _ _
  have hupper : c ≤ mass v g := hc₁ g
  change v (.inl (0,j)) + (∑ i ∈ (univ.map (Walsh.topEmbedding e 0))ᶜ, l i)/(k:ℝ) ≤
    13*(v (.inl (0,j))+a)
  have ha : 0 ≤ a := le_max_left _ _
  linarith only [ha,hupper,hlower,hmin 0 j,hdiv]

/-- The cover transfer only needs this ratio bound, the shift budget
and agreement of the Walsh signs. -/
theorem walsh_comparison (hl : Positive l) (hk : 2 ≤ k)
    (hn : (t+1)*(2*k)+b=n) (hd : t+1=2^d) (hb : b ≤ (t+1)*(2*k)) :
    ∃ (W : Flat (0 : Fin (t+1))) (a : ℝ), 0 ≤ a ∧
      W.PairFloor (l ∘ arrange l hn) a ∧
      6*(k:ℝ)*a ≤ (∑ i ∈ (univ.map (Walsh.topEmbedding (arrange l hn) 0))ᶜ, l i) ∧
      rho univ k l ≤ (65/2:ℝ) * rho univ k (Flat.shifted 0 (l ∘ arrange l hn) a) := by
  obtain ⟨W,a,ha,hw,hm,he⟩ := walsh_arrangement hl hk hn hd hb
  refine ⟨W,a,ha,hw,hm,?_⟩
  rw [show (65/2:ℝ) = (5/2:ℝ)*13 by norm_num]
  exact rho_shift_scaled hl hk (Walsh.topEmbedding (arrange l hn) 0) ha
    (by norm_num : (0:ℝ)<13) he

end TR03
