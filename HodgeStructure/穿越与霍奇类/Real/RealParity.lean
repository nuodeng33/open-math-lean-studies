import CycleHorizon

/-! Real spectra at the one-reading endpoint. The two signs of a single
weight give complementary parity classes. Shorter intervals can be covered
by a single winner, even when both signs are available. -/

open Finset
open scoped Classical
noncomputable section
namespace SpectralMenu.Renewal

variable {r : ℕ}

private def signedFreq (i : Fin r) : ℝ :=
  if i.val = 1 then -1 else (i.val : ℝ) + 1

private def signedModes (r : ℕ) : Modes r where
  a i := signedFreq i
  nz i := by
    rw [Complex.ofReal_ne_zero]
    unfold signedFreq
    split
    · norm_num
    · positivity
  inj := by
    intro i j h
    have he := Complex.ofReal_injective h
    unfold signedFreq at he
    apply Fin.ext
    split_ifs at he with hi hj hj
    · omega
    · linarith [Nat.cast_nonneg (α := ℝ) j.val]
    · linarith [Nat.cast_nonneg (α := ℝ) i.val]
    exact Nat.cast_inj.mp (add_right_cancel he)

private def signedPair (hr : 2 ≤ r) (c : ℂ) : Profile r :=
  ⟨fun i => (if i = ⟨0, by omega⟩ then 1 else 0) +
            (if i = ⟨1, by omega⟩ then c else 0), by
    intro i hi
    simp [Fin.ext_iff, hi]⟩

private theorem signed_read (hr : 2 ≤ r) (c : ℂ) (n : ℕ) :
    read (signedModes r) (signedPair hr c) n = 1 + c * (-1 : ℂ)^n := by
  simp only [read, signedPair, add_mul, ite_mul, zero_mul, sum_add_distrib]
  rw [Fintype.sum_ite_eq', Fintype.sum_ite_eq']
  simp [signedModes, signedFreq]

/-- Two profiles on the same real spectrum cover every index at slack r-2. -/
theorem two_parities {r : ℕ} (hr : 2 ≤ r) :
    ∃ F : Modes r, (∀ i, ∃ a : ℝ, F.a i = (a : ℂ)) ∧
      ∃ x y : Profile r, ∀ n, Ends F x (r-2) n ∨ Ends F y (r-2) n := by
  refine ⟨signedModes r, fun i => ⟨signedFreq i, rfl⟩,
          signedPair hr 1, signedPair hr (-1), ?_⟩
  intro n
  by_cases h : (n+(r-1)) % 2 = 0
  · right
    intro i hi hir
    rw [signed_read, show i = r-1 by omega, (Nat.even_iff.mpr h).neg_pow]
    norm_num
  left
  intro i hi hir
  have ho : Odd (n+(r-1)) := Nat.odd_iff.mpr (by omega)
  rw [signed_read, show i = r-1 by omega, ho.neg_pow]
  norm_num

/-- One profile suffices through length r-1. Once length r is reached
the capacity bound forces two, and the assumed pair suffices at every length. -/
theorem parity_cover {r m : ℕ} {A : Type} (F : A → Modes r) (hr : 2 ≤ r)
    (hm : r ≤ m) (a : A) (x y : Profile r)
    (hp : ∀ n, Ends (F a) x (r-2) n ∨ Ends (F a) y (r-2) n)
    (b N j : ℕ) (hj : 0 < j) :
    Covers (slack F m (r-2) b N) j ↔ (N ≤ r-1 ∨ 2 ≤ j) := by
  constructor
  · intro h
    by_cases hj₂ : 2 ≤ j
    · exact Or.inr hj₂
    have hb := short_lower F hr hm h
    rw [show j = 1 by omega, one_mul] at hb
    exact Or.inl (by omega)
  rintro (hN | hj₂)
  · obtain ⟨z, hz, _⟩ := exists_winner (F a) hr (b+(N-1))
    refine ⟨{(a,z)}, singleton_nonempty _, ?_, ?_⟩
    · rw [card_singleton]
      omega
    intro i
    refine ⟨(a,z), mem_singleton_self _, (slack_iff F hr hm (a,z) i).mpr ?_⟩
    exact leftward (F a) z hz (by omega) (by omega)
  refine ⟨{(a,x), (a,y)}, insert_nonempty _ _, card_le_two.trans hj₂, ?_⟩
  intro i
  rcases hp (b+i.val) with hx | hy
  · exact ⟨(a,x), mem_insert_self _ _, (slack_iff F hr hm (a,x) i).mpr hx⟩
  exact ⟨(a,y), mem_insert_of_mem (mem_singleton_self _),
    (slack_iff F hr hm (a,y) i).mpr hy⟩

end SpectralMenu.Renewal
end
