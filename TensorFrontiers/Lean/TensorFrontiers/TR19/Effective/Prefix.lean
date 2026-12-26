module

public import TensorFrontiers.TR19.Effective.Quick
public import TensorFrontiers.TR19.Reduction

/-! Reduce a format ending in an odd square to a shorter exact dimension test. -/

@[expose] public section
set_option autoImplicit false

namespace TensorFrontiers.TR19.Effective

private theorem ofFn_prependMany {e : ℕ} (L : List ℕ) (m : Fin e → ℕ) :
    List.ofFn (prependMany L m) = L ++ List.ofFn m := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    change List.ofFn (prepend a (prependMany L m)) = _
    rw [List.ofFn_succ]
    change a :: List.ofFn (prependMany L m) = _
    rw [ih]
    rfl

private theorem same_modes {d e : ℕ} {n : Fin d → ℕ} {m : Fin e → ℕ}
    (h : List.ofFn n = List.ofFn m) : ModePermutation n m := by
  have hlen : d = e := by simpa using congrArg List.length h
  subst e
  exact ⟨Equiv.refl _, fun i => congrFun (List.ofFn_injective h) i⟩

/-- Reassemble the modes without changing their order. -/
private theorem prefix_modes {d e : ℕ} (n : Fin (d + e) → ℕ) (m : Fin e → ℕ)
    (h : ∀ i, n (Fin.natAdd d i) = m i) :
    ModePermutation n (prependMany (List.ofFn fun i : Fin d => n (Fin.castAdd e i)) m) := by
  apply same_modes
  rw [ofFn_prependMany, List.ofFn_add]
  exact congrArg (fun f => List.ofFn (fun i : Fin d => n (Fin.castAdd e i)) ++ List.ofFn f)
    (funext h)

/-- For dimensions L followed by k,p,p, check the adjacent Hurwitz–Radon
conditions and sharpness of the dimension bound on L followed by k. -/
def oddPrefix : {d : ℕ} → (Fin d → ℕ) → Option ℕ
  | 0, _ => none
  | 1, _ => none
  | 2, _ => none
  | d + 3, n =>
    let t := fun i : Fin 3 => n (Fin.natAdd d i)
    let L := List.ofFn fun i : Fin d => n (Fin.castAdd 3 i)
    let v := fun i : Fin (d + 1) => n (Fin.castAdd 2 i)
    if t 2 = t 1 ∧ t 1 % 2 = 1 ∧
       (hrDim (t 0 - 1) ∣ t 1 - 1 ∨ hrDim (t 0 - 1) ∣ t 1 + 1) ∧
       quick (d + 1) v = some L.prod then
      some (L.prod * (t 0 * (t 1 - 1) + 1))
    else none

theorem oddPrefix_sound {d : ℕ} (n : Fin d → ℕ) (hn : ∀ i, 2 ≤ n i) (hm : Monotone n)
    {r : ℕ} (he : oddPrefix n = some r) : reciprocal n r := by
  rcases d with _ | _ | _ | d
  · contradiction
  · contradiction
  · contradiction
  rw [oddPrefix] at he
  dsimp only at he
  split at he
  · rename_i h
    obtain ⟨ht,ho,hh,hq⟩ := h
    obtain rfl := Option.some.inj he
    let t := fun i : Fin 3 => n (Fin.natAdd d i)
    let L := List.ofFn fun i : Fin d => n (Fin.castAdd 3 i)
    let v := fun i : Fin (d + 1) => n (Fin.castAdd 2 i)
    have hn' (i) : 0 < n i := (by decide : 0 < 2).trans_le (hn i)
    have hk : 0 < t 0 := hn' _
    have hp : 2 ≤ t 1 := hn _
    have hL : ∀ i ∈ L, 0 < i := by
      intro i hi
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hi
      exact hn' _
    have hv : reciprocal v L.prod := quick_sound v (fun i => hn _)
      (fun _ _ hle => hm hle) hq
    have hshort : ModePermutation v (prependMany L ![t 0]) := by
      apply prefix_modes (d := d) v ![t 0]
      intro i
      fin_cases i
      rfl
    have hlong : ModePermutation n (prependMany L ![t 0,t 1,t 1]) := by
      apply prefix_modes (d := d) n ![t 0,t 1,t 1]
      intro i
      fin_cases i
      · rfl
      · rfl
      exact ht
    have hhr : t 0 ≤ max (rho (t 1 - 1)) (rho (t 1 + 1)) := by
      rcases hh with hl | hr
      · exact le_max_of_le_left ((hrAdmissible_iff _ _ (by omega)).mp hl)
      exact le_max_of_le_right ((hrAdmissible_iff _ _ (Nat.succ_pos _)).mp hr)
    change reciprocal n (L.prod * (t 0 * (t 1 - 1) + 1))
    refine ⟨Nat.mul_pos hv.1 (Nat.succ_pos _),?_⟩
    rw [hlong.tau_eq hn', Nat.cast_mul, Nat.cast_add, Nat.cast_mul,
      Nat.cast_sub (by omega : 1 ≤ t 1), Nat.cast_one]
    apply (tau_odd_reduction_iff L _ _ hL hk (Nat.odd_iff.mpr ho) hp).mpr
    exact ⟨hhr,(hshort.tau_eq (fun i => hn' _)).symm.trans hv.2⟩
  contradiction

example : oddPrefix ![2,3,7,7,7] = some 258 := by decide +kernel

end TensorFrontiers.TR19.Effective
