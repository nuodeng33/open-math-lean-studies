import FermatLaneDual

namespace FermatLane

def Balanced (x : Word) : Prop :=
  ∀ k : ℕ, k < 110 → Nat.gcd k 110 = 1 → evaluate (height k) x = 0

theorem mult_short : ∀ i : Fin 20, mult i < 110 := by decide +kernel

theorem balanced_enlarge {x : Word} (hx : Balanced x) : x ∈ enlarged :=
  lift_off x (fun i => hx _ (mult_short i) (mult_ok i))

theorem pairing_zero (u : ℕ → ℤ) (hu : Laws u)
    (hs : ∀ a, u (a%110) = u a) {y : Word} (hy : y ∈ base) : evaluate u y = 0 := by
  have hh : base ≤ LinearMap.ker (evaluate u) := by
    rw [base_eq]; simpa only [evaluate_at, hs] using hu
  exact hh hy

theorem modulo (j : ℤ) :
    j • seed - (j%2) • seed ∈ base := by
  have h := base.smul_mem (j / 2) seed_twice
  rw [← two_zsmul seed, smul_smul] at h
  rw [← sub_smul, show j - j%2 = j / 2 * 2 by omega]
  exact h

end FermatLane
