module

public import LogRank.TileShortGram
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Compare normalized volumes in every positive dimension using
one common power. Its values are natural numbers, so the minimum is attained. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Tile

open Matrix Finset
open scoped Classical
variable {n k t : ℕ} {X : Type} [Fintype X]

private def powerIndex (X : Type) [Fintype X] (t : ℕ) :=
  2 * ((Fintype.card X).factorial / t)

private theorem powerIndex_mul {u : Fin t → EuclideanSpace ℝ X} (ht : 0 < t)
    (hi : LinearIndependent ℝ u) :
    t * powerIndex X t = 2 * (Fintype.card X).factorial := by
  have h := hi.fintype_card_le_finrank
  rw [Fintype.card_fin,finrank_euclideanSpace] at h
  unfold powerIndex
  rw [mul_left_comm,Nat.mul_div_cancel' (Nat.dvd_factorial ht h)]

private theorem least_list (V : Submodule ℝ (EuclideanSpace ℝ X)) {a : ℝ}
    (h : ¬ width V a) :
    ∃ (n : ℕ) (b : Fin n → EuclideanSpace ℝ X),
      0 < n ∧ LinearIndependent ℝ b ∧ (∀ i, b i ∈ V) ∧ (∀ i, integral (b i)) ∧
      ∀ {t : ℕ} (u : Fin t → EuclideanSpace ℝ X), 0 < t → LinearIndependent ℝ u →
        (∀ i, u i ∈ V) → (∀ i, integral (u i)) →
        mass b ^ powerIndex X n ≤ mass u ^ powerIndex X t := by
  let P (d : ℕ) := ∃ (n : ℕ) (b : Fin n → EuclideanSpace ℝ X),
    0 < n ∧ LinearIndependent ℝ b ∧ (∀ i, b i ∈ V) ∧ (∀ i, integral (b i)) ∧
    mass b ^ powerIndex X n = d
  have hx {t : ℕ} {u : Fin t → EuclideanSpace ℝ X} (hu : ∀ i, integral (u i)) :
      ∃ d : ℕ, mass u ^ powerIndex X t = d := by
    obtain ⟨d,hd⟩ := integral_mass_sq hu
    refine ⟨d ^ ((Fintype.card X).factorial / t), ?_⟩
    rw [powerIndex,pow_mul,hd,Nat.cast_pow]
  have hex : ∃ d, P d := by
    unfold width at h
    push Not at h
    obtain ⟨t,u,hi,hv,hu,he⟩ := h
    have ht : 0 < t := by
      by_contra! ht
      obtain rfl := Nat.eq_zero_of_le_zero ht
      simp [mass] at he
    obtain ⟨d,hd⟩ := hx hu
    exact ⟨d,t,u,ht,hi,hv,hu,hd⟩
  obtain ⟨n,b,hn,hi,hv,hb,he⟩ := Nat.find_spec hex
  refine ⟨n,b,hn,hi,hv,hb,?_⟩
  intro t u ht hi' hv' hu
  obtain ⟨d,hd⟩ := hx hu
  rw [he,hd]
  exact Nat.cast_le.mpr (Nat.find_min' hex (m := d) ⟨t,u,ht,hi',hv',hu,hd⟩)

theorem short_exact (V : Submodule ℝ (EuclideanSpace ℝ X)) {a : ℝ}
    (ha : 0 < a) (h : ¬ width V a) :
    ∃ (l : ℝ) (n : ℕ) (b : Fin n → EuclideanSpace ℝ X),
      0 < l ∧ l < a ∧ 0 < n ∧ width V l ∧ LinearIndependent ℝ b ∧
      (∀ i, b i ∈ V) ∧ (∀ i, integral (b i)) ∧ mass b = l^n := by
  obtain ⟨n,b,hn,hi,hv,hb,hmin⟩ := least_list V h
  let l := mass b ^ (n:ℝ)⁻¹
  have hl : 0 < l := Real.rpow_pos_of_pos (mass_pos hi) _
  have he : l^n = mass b := Real.rpow_inv_natCast_pow (mass_nonneg b) hn.ne'
  have hw : width V l := by
    intro t u hi' hv' hu
    by_cases ht : t = 0
    · subst t
      simp [mass]
    have hp := powerIndex_mul (Nat.pos_of_ne_zero ht) hi'
    have hne : powerIndex X t ≠ 0 := by
      intro hz
      rw [hz,mul_zero] at hp
      exact (by positivity : 0 < 2*(Fintype.card X).factorial).ne hp
    apply (pow_le_pow_iff_left₀ (by positivity) (mass_nonneg u) hne).mp
    rw [← pow_mul,hp,← powerIndex_mul hn hi,pow_mul,he]
    exact hmin u (Nat.pos_of_ne_zero ht) hi' hv' hu
  have hl' : l < a := by
    by_contra! hs
    exact h (fun u hu hv' hi' => (pow_le_pow_left₀ ha.le hs _).trans (hw u hu hv' hi'))
  exact ⟨l,n,b,hl,hl',hn,hw,hi,hv,hb,he.symm⟩

end LogRank.Tile
