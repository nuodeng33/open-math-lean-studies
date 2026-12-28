import GramPrice

open Polynomial TraceCost
open Matrix (trace)
open scoped Classical
noncomputable section
namespace BoundaryGram

open LogRank LogRank.Jet LogRank.Compression Matrix Finset LetterCost

variable {X Z : Type} [Fintype X] [Fintype Z] {k d n : ℕ} {a b C : ℝ}

open LogRank.NilTest LogRank.Square LogRank.Grade

/-- The antecedent is exactly LogRank.NilTest.CoversFits
(LiftOrders.lean at 0c7a1e67). The output is tested on the
signed signal and the normalized product traces alone. -/
def Passes (T : Finset ℕ) (k d : ℕ) (C : ℝ) : Prop :=
  ∀ {X Z : Type} [Fintype X] [Fintype Z] (z : X → Z → ℝ) (x : X) (f : X → Unit → Bool)
    (p : Key Z d → ℝ) (a L R ε : ℝ),
    0 < a → a ≤ ε → ε ≤ 1 → 2*(k:ℝ) ≤ L → (2*(k:ℝ)/L)^k ≤ ε → 1 ≤ R →
    ((d+d:ℕ):ℝ)+1 ≤ ε^2 * (R^(2*k+1))^2 →
    DegreeLE p k → p (empty Z d) = 0 → en p ≤ 1 →
    let u := damp Z d L *ᵥ p
    let q := quad (-a) u
    (∀ i, Jet.eval (z i - z x) ⬝ᵥ u =
      (a/2) * (Paths.signed f i () - Paths.signed f x ())) →
    (∀ i, Jet.eval (z i - z x) ⬝ᵥ q = 0) →
    (∀ t ∈ T, ∀ H : Op Z d, Moment.Contractive H →
      (∀ i, H.col i ∈ pos (fun _ => 1) d z x) →
      en (Square.read H q t) ≤ ε^2*(1+Angle.mass H)) →
    ∀ c : X → ℝ,
      (∑ i, c i * ((a/2) * (Paths.signed f i () - Paths.signed f x ())))^4 ≤
        (C*ε) * (score (fun i => z i - z x) c R (d+d))^2

theorem one_signal (z : X → Z → ℝ) (x : X) (f : X → Unit → Bool)
    (p : Key Z d → ℝ) (a L R ε : ℝ)
    (hC : 0 ≤ C) (he : 0 < ε) (hr : 1 ≤ R) (hp : p (Jet.empty _ _) = 0)
    (hv : ∀ i, Jet.eval (z i - z x) ⬝ᵥ (damp Z d L *ᵥ p) =
      (a/2) * (Paths.signed f i () - Paths.signed f x ())) :
    (∃ g : Key Z (d+d) → ℝ, (∀ i,
        Jet.eval (R • (z i - z x)) ⬝ᵥ g =
          Jet.eval (z i - z x) ⬝ᵥ (damp Z d L *ᵥ p)) ∧ en g^2 ≤ C*ε) ↔
    ∀ c : X → ℝ,
      (∑ i, c i * ((a/2) * (Paths.signed f i () - Paths.signed f x ())))^4 ≤
        (C*ε) * (score (fun i => z i - z x) c R (d+d))^2 := by
  have hh : ∀ i, Jet.eval (L⁻¹ • (z i-z x)) ⬝ᵥ p =
      (a/2) * (Paths.signed f i () - Paths.signed f x ()) :=
    fun i => (raw_scale L _ _).symm.trans (hv i)
  have h := refit_iff (fun i => z i - z x) x (sub_self _) p hp (Nat.le_add_right d d)
    L⁻¹ (zero_lt_one.trans_le hr).ne' (mul_nonneg hC he.le)
  simp_rw [hh] at h
  simp_rw [hv]
  exact h

theorem equivalent {T : Finset ℕ} (hC : 0 ≤ C) :
    Passes T k d C ↔ CoversFits T k d C := by
  constructor
  · intro h A B _ _ z x f p a L R ε ha ho he hl ht hr hs hp hz hn
    dsimp only
    intro hv hq hw
    exact (one_signal z x f p a L R ε hC (ha.trans_le ho) hr hz hv).mpr
      (h z x f p a L R ε ha ho he hl ht hr hs hp hz hn hv hq hw)
  · intro h A B _ _ z x f p a L R ε ha ho he hl ht hr hs hp hz hn
    dsimp only
    intro hv hq hw
    exact (one_signal z x f p a L R ε hC (ha.trans_le ho) hr hz hv).mp
      (h z x f p a L R ε ha ho he hl ht hr hs hp hz hn hv hq hw)

theorem band {T : Finset ℕ} (hC : 0 ≤ C) (h : Passes T k d C)
    (hd : 2*k ≤ d) (hs : 1 ≤ n) (hk : 6*n ≤ k) : Hits T n :=
  CoversFits.band ((equivalent hC).mp h) hd hs hk

theorem empty_threshold (hk : 1 ≤ k) (hd : 2*k ≤ d) :
    (∃ c : ℝ, 0 ≤ c ∧ Passes ∅ k d c) ↔ k ≤ 5 := by
  constructor
  · rintro ⟨c,hc,h⟩
    by_contra! hn
    exact Finset.notMem_empty 2 (CoversFits.two_mem ((equivalent hc).mp h) (by omega) hd)
  · intro h
    exact ⟨1,zero_le_one,(equivalent zero_le_one).mpr (covers_empty hk h)⟩

end BoundaryGram
end
