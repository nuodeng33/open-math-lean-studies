module

public import ReflectionB.Exhaust

/-! A single rational discriminating polynomial works on the whole complement, not only at independent labels. -/
@[expose] public section
namespace MultiplicationBudget.ReflectionB
open OrderedB MvPolynomial Filter
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 2000000

open Ultra

abbrev Test (m : ℕ) := {p : MP m // p ≠ 0}

/-- Any property admitting transfer back from a fiber at independent labels holds on a
rational principal open. No implicit size bound on the exceptional locus is needed. -/
theorem shrink {m : ℕ} (prop : (Fin m → ℂ) → Prop)
    (transfer : ∀ {ι : Type} (u : Ultrafilter ι) (y : ι → Fin m → ℂ),
      AlgebraicIndependent ℚ (pack u y) → ∀ᶠ i in u, prop (y i)) :
    ∃ p : MP m, p ≠ 0 ∧ ∀ y : Fin m → ℂ, aeval y p ≠ 0 → prop y := by
  classical
  by_contra! bad
  let ι := Finset (Test m)
  have ex (s : ι) : ∃ z : Fin m → ℂ, (∀ p ∈ s, aeval z p.val ≠ 0) ∧ ¬ prop z := by
    let W := ∏ p ∈ s, p.val
    have hn : W ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ => p.property
    obtain ⟨z,hz,hp⟩ := bad W hn
    unfold W at hz
    rw [map_prod] at hz
    exact ⟨z,Finset.prod_ne_zero_iff.mp hz,hp⟩
  choose y hy hn using ex
  let u := Ultrafilter.of (atTop : Filter ι)
  have hi : AlgebraicIndependent ℚ (pack u y) := by
    refine algebraicIndependent_iff.mpr ?_
    intro p hp
    by_contra ne
    let s : Test m := ⟨p,ne⟩
    have hs : ∀ᶠ i in u, ({s} : ι) ≤ i :=
      (eventually_ge_atTop {s}).filter_mono (Ultrafilter.of_le _)
    rw [pack_eval] at hp
    have he : ∀ᶠ i in u, aeval (y i) p = 0 := (eq_iff u (y := 0)).mp hp
    obtain ⟨i,h₁,h₂⟩ := (hs.and he).exists
    exact hy i s (h₁ (Finset.mem_singleton_self _)) h₂
  obtain ⟨i,h⟩ := (transfer u y hi).exists
  exact hn i h

theorem generic_degree :
    ∃ p : MP 33, p ≠ 0 ∧ ∀ y : Slots ℂ, aeval y p ≠ 0 →
      Finite (Fiber y) ∧ Nat.card (Fiber y) = N :=
  shrink (fun y : Slots ℂ => Finite (Fiber y) ∧ Nat.card (Fiber y) = N)
    (fun u _ => transferred u)

end
end MultiplicationBudget.ReflectionB
