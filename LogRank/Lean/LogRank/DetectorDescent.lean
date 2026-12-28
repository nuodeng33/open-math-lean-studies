module

public import LogRank.DetectorCosts

/-! Amplification and dimension descent exclude a high-response
population under the independent probe bound. This implements the
crossed-pair step with explicit parameters. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Compression

open Finset Matrix Angle Real
variable {I J X Y Z H L : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y] [Fintype Z]
    [Fintype H] [Fintype L] {A B C D P Q : Matrix I I ℝ} {M : Matrix I J ℝ}
    {a b t s d r : ℝ} {g n m : ℕ}


omit [Fintype Y]
variable {V U T : Finset Y} {Q : Matrix Z (H × L) ℝ} {n k p : ℕ}

theorem detector_stage (C : Moment.CrossWitness Q ((n:ℝ)^64) (n:ℝ)⁻¹ V)
    (hQ : Moment.Contractive Q) (hn : 8 ≤ n) (hp : n^3 ≤ p) (hp' : p ≤ n^4) :
    stage C.v C.w n p := by
  have hb : (8:ℝ) ≤ n := by exact_mod_cast hn
  have ht : (n:ℝ)^2 ≤ p := by
    exact_mod_cast le_trans (Nat.pow_le_pow_right (by omega : 0 < n) (by decide : 2 ≤ 3)) hp
  have h₁ (i) : en (mono (C.v i) (256*p)) = 1 := by
    rw [en_mono,show en (C.v i) = 1 from C.left i,one_pow]
  have h₂ (i) : en (mono (C.w i) (256*p)) = 1 := by
    rw [en_mono,show en (C.w i) = 1 from C.right i,one_pow]
  have hn' : 0 < n := by omega
  exact cross_recovery h₁ h₂ (by positivity) (crossing_fit C hQ hb ht)
    (crossing_loss C hQ hb (lt_of_lt_of_le (by positivity) hp) (by exact_mod_cast hp'))

def Room (H L : Type) [Fintype H] [Fintype L] (n : ℕ) : Prop :=
  8 ≤ n ∧ ∃ k : ℕ, 0 < k ∧ 2^k ≤ n ∧ (ambient H L)^256 ≤ (n:ℝ)^(9*k)

theorem no_witness (hd : Room H L n) (hV : V.Nonempty) (hQ : Moment.Contractive Q)
    (C : Moment.CrossWitness Q ((n:ℝ)^64) (n:ℝ)⁻¹ V) : False := by
  obtain ⟨hn,k,hk,he,ha⟩ := hd
  have : Nonempty V := hV.coe_sort
  obtain ⟨h₀,h₁⟩ := powers_range hn he
  obtain ⟨j,hj,hbad⟩ := missing_scale (v := C.v) (w := C.w) C.left C.right
    (by exact_mod_cast hn) hk h₀ ha
  exact hbad (detector_stage C hQ hn (h₁ j hj.le).1 (h₁ j hj.le).2)

open Moment
variable {A : Y → Matrix H I ℝ} {R : Matrix H H ℝ} {S : Matrix L I ℝ}

theorem good_half (hd : Room H L n) (h : Prepared ((n:ℝ)^64) A U R)
    (hQ : Contractive Q) (hS : Contractive S)
    {b : Y → Z → ℝ} (hb : ∀ i ∈ U, b i ⬝ᵥ b i ≤ 1)
    (he : ∀ i ∈ U, flat (A i * Sᵀ) = Qᵀ *ᵥ b i)
    (hp : ∀ w : L → ℝ, w ⬝ᵥ w = 1 → probe Q R w ≤ ((n:ℝ)^64)⁻¹) :
    U.card ≤ 2*(small U A S (n:ℝ)⁻¹).card := by
  have hn : 0 < n := lt_of_lt_of_le (by decide) hd.1
  rcases h.cross (by positivity : 0 < (n:ℝ)⁻¹) hQ hS hb he hp with hh|⟨V,_,hu,⟨C⟩⟩
  · exact hh
  have hv : V.Nonempty := Finset.card_pos.mp (by have := h.nonempty.card_pos; omega)
  exact (no_witness hd hv hQ C).elim

theorem crossed_contraction (A : Y → Matrix H I ℝ) (hn : 8 ≤ n)
    (hT : T.Nonempty) (hA : ∀ i, Angle.mass (A i) ≤ 1) :
    ∃ U ⊆ T, ∃ R : Matrix H H ℝ, U.Nonempty ∧ Angle.mass R ≤ 1 ∧
      log ((T.card:ℝ) / U.card) ≤ (n:ℝ)^64 * log ((Fintype.card H:ℝ) * Fintype.card I + 1) ∧
      ∀ (L Z : Type) [Fintype L] [Fintype Z], Room H L n →
      ∀ (Q : Matrix Z (H × L) ℝ) (S : Matrix L I ℝ), Contractive Q → Contractive S →
      ∀ b : Y → Z → ℝ, (∀ i ∈ U, b i ⬝ᵥ b i ≤ 1) →
      (∀ i ∈ U, flat (A i * Sᵀ) = Qᵀ *ᵥ b i) →
      (∀ w : L → ℝ, w ⬝ᵥ w = 1 → probe Q R w ≤ ((n:ℝ)^64)⁻¹) →
      U.card ≤ 2*(small U A S (n:ℝ)⁻¹).card := by
  have hK : (1:ℝ) < (n:ℝ)^64 :=
    one_lt_pow₀ (by exact_mod_cast (by omega : 1 < n)) (by decide)
  obtain ⟨U,hs,R,hc,h⟩ := prepare_cross hK hT hA
  exact ⟨_,hs,R,h.nonempty,h.frame.budget,hc,
    fun _ _ _ _ hd _ _ hQ hS _ hb he hp => good_half hd h hQ hS hb he hp⟩

end LogRank.Compression
