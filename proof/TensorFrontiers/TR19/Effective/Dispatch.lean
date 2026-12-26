module

public import TensorFrontiers.TR19.Effective.Prefix
public import TensorFrontiers.TR19.Effective.Special
public import TensorFrontiers.TR19.Xor.Witness

/-! Extend certified answers by a Hurwitz–Radon action or a matching XOR witness.
The search is only a sufficient test. A miss leaves the general equation available. -/

@[expose] public section
set_option autoImplicit false

namespace TensorFrontiers.TR19.Effective

variable {d : ℕ}

/-- Matching the mass of the zero XOR component to the slicing bound certifies
optimality. No assumption about the maximizer of the smaller problem is needed. -/
theorem xor_extension {n : Fin (d+1) → ℕ} (hn : ∀ i, 2 ≤ n i) (hu : ∀ i, n i ≤ 8)
    {k : ℕ} (hk : reciprocal (fun i : Fin d => n i.succ) k)
    (he : Xor.counts (d+1) n 0 = n 0 * k) : reciprocal n (n 0 * k) := by
  have hp (i) : 0 < n i := lt_of_lt_of_le (by decide : 0 < 2) (hn i)
  have hpos := Nat.mul_pos (hp 0) hk.1
  refine ⟨hpos,le_antisymm ?_ ?_⟩
  · obtain ⟨T,hf,hs⟩ := Xor.available n hp hu
    have h := ((tau_isGreatest n hp).1 T).trans hs
    rw [hf,he] at h
    exact (le_div_iff₀ (by positivity : (0:ℝ) < Real.sqrt ((n 0 * k : ℕ) : ℝ))).mpr h
  have hl := tau_prepend_lower (n 0) (fun i : Fin d => n i.succ) (hp 0) (fun i => hp i.succ)
  have eta : prepend (n 0) (fun i : Fin d => n i.succ) = n := by
    funext j
    cases j using Fin.cases <;> rfl
  rw [eta,hk.2] at hl
  rw [Nat.cast_mul,Real.sqrt_mul (Nat.cast_nonneg _)]
  exact le_trans (by ring_nf; exact le_rfl) hl

/-- When a direct formula misses, recursively try the smaller format obtained
by removing its first mode. Even a successful tail requires an extension proof. -/
def dispatch : (d : ℕ) → (Fin d → ℕ) → Option ℕ
  | 0, _ => none
  | d+1, n =>
    match quick (d+1) n with
    | some k => some k
    | none =>
      match oddPrefix n with
      | some k => some k
      | none =>
        match extra n with
        | some k => some k
        | none =>
          match dispatch d (fun i => n i.succ) with
          | none => none
          | some k =>
            if (∃ i : Fin d, hrDim (n 0 - 1) ∣ n i.succ) ∨
                ((∀ i, n i ≤ 8) ∧ Xor.counts (d+1) n 0 = n 0 * k) then
              some (n 0 * k)
            else none

theorem dispatch_of_quick {n : Fin d → ℕ} {m : ℕ} (hq : quick d n = some m) :
    dispatch d n = some m := by
  cases d with
  | zero => contradiction
  | succ d => rw [dispatch,hq]

theorem dispatch_sound (n : Fin d → ℕ) (hn : ∀ i, 2 ≤ n i) (hm : Monotone n)
    {r : ℕ} (he : dispatch d n = some r) : reciprocal n r := by
  induction d generalizing r with
  | zero => contradiction
  | succ d ih =>
    rw [dispatch] at he
    split at he
    · rename_i h
      exact quick_sound n hn hm (h.trans he)
    split at he
    · rename_i h
      exact oddPrefix_sound n hn hm (h.trans he)
    split at he
    · rename_i h
      exact extra_sound n (h.trans he)
    split at he
    · contradiction
    rename_i k hk
    split at he
    · rename_i h
      have ht := ih _ (fun i => hn i.succ)
        (fun _ _ hij => hm (Fin.succ_le_succ_iff.mpr hij)) hk
      obtain rfl := Option.some.inj he
      rcases h with ⟨i,hi⟩ | ⟨hu,hc⟩
      · exact extend_reciprocal hn i hi ht
      exact xor_extension hn hu ht hc
    contradiction

end TensorFrontiers.TR19.Effective
