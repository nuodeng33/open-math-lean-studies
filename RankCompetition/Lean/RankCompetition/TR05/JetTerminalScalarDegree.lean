module

public import RankCompetition.TR05.JetTerminalScalarData

/-!
Degree and support bounds for the packed scalar frame.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.TR05.Jet.Terminal.Scalar

variable {N u k L : ℕ}

theorem digit_lt (hu : 1 ≤ u) (a : Option (Fin (u-1))) : digit (u:=u) a < u := by
  cases a with
  | none => exact hu
  | some i => exact show i.val + 1 < u by omega

theorem digit_inj : Function.Injective (digit (u:=u)) := by
  intro a b h
  cases a <;> cases b <;> simp [digit] at h ⊢
  exact Fin.ext h

theorem word_lt (hu : 1 ≤ u) (a : Option (Fin (u-1))) (m : ℕ) :
    word (u:=u) a m < (m+1)*u := by
  rw [word,Nat.succ_mul]
  exact Nat.add_lt_add_left (digit_lt hu a) _

theorem word_inj (hu : 1 ≤ u) {a b : Option (Fin (u-1))} {m n : ℕ}
    (h : word (u:=u) a m = word (u:=u) b n) : a = b ∧ m = n := by
  have h₁ := word_lt hu a m
  have h₂ := word_lt hu b n
  dsimp only [word] at h h₁ h₂
  have hm : m = n := by
    rcases lt_trichotomy m n with h' | h' | h'
    · have := Nat.mul_le_mul_right u (show m+1 ≤ n by omega)
      omega
    · exact h'
    · have := Nat.mul_le_mul_right u (show n+1 ≤ m by omega)
      omega
  subst n
  exact ⟨digit_inj (Nat.add_left_cancel h),rfl⟩

theorem within (hu : 1 ≤ u) (hk : u < k) {a : Option (Fin (u-1))} {m : ℕ} :
    m < lengths u k a ↔ word (u:=u) a m < k+u-1 := by
  rw [lengths,Nat.lt_succ_iff,Nat.le_div_iff_mul_le hu,word]
  have := digit_lt hu a
  omega

theorem entries_zero (hu : 1 ≤ u) (hk : u < k) (a : Option (Fin (u-1))) (m : ℕ)
    (hm : lengths u k a ≤ m) : entries u k a m = 0 := by
  have h := mt (within hu hk (a:=a) (m:=m)).mpr (not_lt.mpr hm)
  funext i
  have h₁ : word (u:=u) a m ≠ i.val := by omega
  have h₂ : ¬ (i.val+1 < u ∧ word (u:=u) a m = k+i.val) := by omega
  simp [entries,h₁,h₂]

theorem total_length (hu : 1 ≤ u) (hk : u < k) :
    (∑ a, lengths u k a) ≤ k+u-1 := by
  let f : (Σ a, Fin (lengths u k a)) → Fin (k+u-1) :=
    fun p => ⟨word (u:=u) p.1 p.2.val,(within hu hk).mp p.2.isLt⟩
  have hi : Function.Injective f := by
    rintro ⟨a,i⟩ ⟨b,j⟩ h
    have he : word (u:=u) a i.val = word (u:=u) b j.val := congrArg Fin.val h
    obtain ⟨rfl,hij⟩ := word_inj hu he
    obtain rfl := Fin.ext hij
    rfl
  simpa only [Fintype.card_sigma,Fintype.card_fin] using Fintype.card_le_of_injective f hi

end RankCompetition.TR05.Jet.Terminal.Scalar
