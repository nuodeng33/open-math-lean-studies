module

public import LogRank.TwinMinorStrips

/-! Either the coefficient matrix produces a small family of
rank-halving column strips, or it has a twin minor using at least
a quarter of the available coordinate dimension in each side. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace LogRank.TwinMinor

variable {X Y : Type} {r : ℕ} {f : X → Y → Bool}

theorem code_eq_iff {A : Matrix Y (Fin r) ℝ} (c : Fin r → Y)
    (he : ∀ x y, bitMatrix f x y = ∑ j, A y j * (if f x (c j) then 1 else 0))
    (x z : X) : (fun i => f x (c i)) = (fun i => f z (c i)) ↔ f x = f z := by
  refine ⟨fun h => ?_,fun h => funext fun i => congrFun h (c i)⟩
  funext y
  have h₁ : bitMatrix f x y = bitMatrix f z y := by
    rw [he,he]
    exact Finset.sum_congr rfl fun j _ => by rw [show f x (c j) = f z (c j) from congrFun h j]
  cases hx : f x y <;> cases hz : f z y <;> simp [hx,hz] at h₁ ⊢

variable [Fintype X] [Fintype Y]

theorem library_or_large (f : X → Y → Bool) :
    let r := (bitMatrix f).rank
    Library (Thin (Function.swap f) ((r+1)/2)) Finset.univ (r+1) ∨
      ∃ (c : Fin r ↪ Y) (A : Matrix Y (Fin r) ℝ) (k : ℕ),
        (∀ x z, (fun i => f x (c i)) = (fun i => f z (c i)) ↔ f x = f z) ∧
        (∀ x y, bitMatrix f x y = ∑ j, A y j * (if f x (c j) then 1 else 0)) ∧
        r ≤ 4*k ∧ Nonempty (TwinMinor A k) := by
  obtain ⟨c,A,k,_,he,hw,_,_,hl,_,_⟩ := basis_summary f
  by_cases hs : (bitMatrix f).rank ≤ 4*k
  · exact Or.inr ⟨c,A,k,code_eq_iff c he,he,hs,hw⟩
  left
  have hd : 2*k+1 ≤ ((bitMatrix f).rank+1)/2 := by omega
  exact hl.weaken (fun _ ht => Nat.le_trans ht hd)
    (Nat.succ_le_succ (Nat.sub_le _ _))

/-- The code in the second branch is injective on tables whose
repeated rows have been removed. -/
theorem direction_or_large (hf : Function.Injective f) :
    let r := (bitMatrix f).rank
    Direction f ((r+1)/2) (r+1) ∨
      ∃ (code : X → Fin r → Bool) (A : Matrix Y (Fin r) ℝ) (k : ℕ),
        Function.Injective code ∧
        (∀ x y, bitMatrix f x y = ∑ j, A y j * (if code x j then 1 else 0)) ∧
        r ≤ 4*k ∧ Nonempty (TwinMinor A k) := by
  rcases library_or_large f with h | ⟨c,A,k,hi,he,hk,hw⟩
  · exact Or.inl (Or.inr (h.extracts (Nat.succ_pos _) (thin_empty _ _)
      (fun _ _ hst ht => ht.subset hst)))
  exact Or.inr ⟨fun x i => f x (c i),A,k,fun x z h => hf ((hi x z).mp h),he,hk,hw⟩

end LogRank.TwinMinor
