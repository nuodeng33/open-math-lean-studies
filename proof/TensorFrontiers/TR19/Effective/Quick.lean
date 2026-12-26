module

public import TensorFrontiers.TR19.Effective.Shortcut
public import TensorFrontiers.TR19.Effective.Wide

/-! Exact shortcuts include arbitrary-order prefix extensions, in addition to
the direct cases for matrices and for three and four modes. -/

@[expose] public section
set_option autoImplicit false

namespace TensorFrontiers.TR19.Effective

def quick : (d : ℕ) → (Fin d → ℕ) → Option ℕ
  | 0, _ => none
  | d+1, n =>
    let size := ∏ i : Fin d, n i.castSucc
    if size ≤ n (Fin.last d) then some size
    else
      match shortcut n with
      | some r => some r
      | none =>
        if ∃ i : Fin d, hrDim (n 0 - 1) ∣ n i.succ then
          (quick d (fun i => n i.succ)).map (fun x => n 0 * x)
        else none

variable {d : ℕ}

theorem extend_reciprocal {n : Fin (d+1) → ℕ} (hn : ∀ i, 2 ≤ n i)
    (i : Fin d) (hi : hrDim (n 0 - 1) ∣ n i.succ)
    {k : ℕ} (hk : reciprocal (fun j : Fin d => n j.succ) k) :
    reciprocal n (n 0 * k) := by
  have hp (j) : 0 < n j := (show 0 < 2 by decide).trans_le (hn j)
  have ht := tau_extension_at (fun j : Fin d => n j.succ) (n 0)
    (fun j => hp j.succ) (hp 0) i (orthMul_of_hrAdmissible _ _ hi)
  have he : prepend (n 0) (fun j : Fin d => n j.succ) = n := by
    funext j
    cases j using Fin.cases <;> rfl
  refine ⟨Nat.mul_pos (hp _) hk.1,?_⟩
  rw [he,hk.2] at ht
  rw [ht,Nat.cast_mul,Real.sqrt_mul (Nat.cast_nonneg _)]
  ring

theorem quick_sound (n : Fin d → ℕ) (hn : ∀ i, 2 ≤ n i) (hm : Monotone n) {r : ℕ}
    (he : quick d n = some r) : reciprocal n r := by
  induction d generalizing r with
  | zero => simp [quick] at he
  | succ d ih =>
    rw [quick] at he
    dsimp only at he
    split at he
    · rename_i hw
      have hp (i) : 0 < n i := (show 0 < 2 by decide).trans_le (hn i)
      obtain rfl := Option.some.inj he
      exact ⟨Finset.prod_pos fun i _ => hp i.castSucc, wide n hp hw⟩
    cases hs : shortcut n with
    | some s =>
      rw [hs] at he
      exact shortcut_sound hn hm (hs.trans he)
    | none =>
      rw [hs] at he
      change (if ∃ i : Fin d, hrDim (n 0 - 1) ∣ n i.succ then
        (quick d (fun i => n i.succ)).map (fun x => n 0 * x) else none) = some r at he
      split at he
      · rename_i hit
        obtain ⟨i,hi⟩ := hit
        obtain ⟨k,hk,rfl⟩ := Option.map_eq_some_iff.mp he
        exact extend_reciprocal hn i hi (ih _ (fun j => hn j.succ)
          (fun _ _ h => hm (Fin.succ_le_succ_iff.mpr h)) hk)
      contradiction

end TensorFrontiers.TR19.Effective
