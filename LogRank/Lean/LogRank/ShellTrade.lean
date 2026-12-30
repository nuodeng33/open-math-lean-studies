module

public import LogRank.ShellUpper
public import LogRank.ShellAccess

/-! Uniform rank-only upper bound and an unrestricted matching order for output width on coordinate queries. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Shell

open Finset Real
open scoped Classical
open Matrix Fork Halo Layers LogRankConjecture
variable {X Y I J : Type} {n d r k m : ℕ} {f : X → Y → Bool}
variable {a b s t : ℝ}

variable [Fintype I] [Fintype J]

theorem shattered (z : X → I → ℝ) (u : X → J → ℝ) (L : Y → Matrix J I ℝ)
    (h : Reads f z u L a) (ha : 1 ≤ a) (xs : Points r → X) (ys : Fin r → Y)
    (he : ∀ i j, f (xs i) (ys j) = decide (i j ≠ 0))
    (hk : 0 < k) (hr : 80 * (k:ℝ) * a ≤ r) :
    ((5:ℝ) * r / (2*k))^k ≤ (Matrix.of (u ∘ xs)).rank := by
  have her : query (z ∘ xs) (u ∘ xs) (L ∘ ys) 0 := by
    intro j
    have h' (i : Points r) : (L ∘ ys) j *ᵥ (z ∘ xs) i =
        (if i j = 0 then (1:ℝ) else -1) • (u ∘ xs) i := by
      simp only [Function.comp_apply,h.read,Paths.signed,Matrix.of_apply,he]
      by_cases ht : i j = 0 <;> simp [ht]
    simp only [h',sub_self,zero_dotProduct,sum_const_zero]
    simp
  have hr' : 2 * k ≤ r := by
    have step := mul_le_mul_of_nonneg_left ha (by positivity : (0:ℝ) ≤ 80*k)
    exact_mod_cast (show 2 * (k:ℝ) ≤ r by linarith)
  exact noise_limit _ _ _ (fun i => h.input (xs i)) (fun i => h.output (xs i))
    (zero_lt_one.trans_le ha) (fun j => h.cost (ys j)) le_rfl (by norm_num) her hk hr'
    (by simpa using hr)

theorem cube_width {z : Points r → I → ℝ} {u : Points r → J → ℝ}
    {L : Option (Fin r) → Matrix J I ℝ}
    (h : Reads (cubeTable r) z u L a) (ha : 1 ≤ a)
    (hk : 0 < k) (hr : 80 * (k:ℝ) * a ≤ r) :
    (200 * a)^k ≤ (Matrix.of u).rank := by
  have hc := shattered z u L h ha (r := r) id some (fun _ _ => rfl) hk hr
  apply le_trans _ hc
  apply pow_le_pow_left₀ (by positivity)
  rw [le_div_iff₀ (by positivity : (0:ℝ) < 2*k)]
  linarith only [hr]

omit [Fintype I] [Fintype J] in
def available (f : X → Y → Bool) (a M : ℝ) : Prop :=
  ∃ (n m : ℕ) (z : X → Fin n → ℝ) (u : X → Fin m → ℝ)
    (L : Y → Matrix (Fin m) (Fin n) ℝ), (n:ℝ) ≤ M ∧ (m:ℝ) ≤ M ∧ Reads f z u L a

omit [Fintype I] [Fintype J] in
theorem trade (r : ℕ) (a : ℝ) (ha : 1 ≤ a) :
    (∀ {X Y : Type} [Fintype X] [Fintype Y] [Nonempty Y]
      (f : X → Y → Bool), (commMatrix f).rank ≤ r →
      ∀ d : ℕ, (r:ℝ) + 1 ≤ a*d → available f a ((3*a)^d)) ∧
    (commMatrix (cubeTable r)).rank = r ∧
    ∀ {k : ℕ}, 0 < k → 80*(k:ℝ)*a ≤ r →
      ∀ {I J : Type} [Fintype I] [Fintype J] {z : Points r → I → ℝ} {u : Points r → J → ℝ}
        {L : Option (Fin r) → Matrix J I ℝ},
        Reads (cubeTable r) z u L a → (200*a)^k ≤ (Matrix.of u).rank :=
  ⟨fun f hr _ hd => compress f hr ha hd, cube_rank r, by
    intro k hk hr I J hI hJ z u L h
    exact cube_width h ha hk hr⟩

end LogRank.Shell
