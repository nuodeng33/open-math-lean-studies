import SharpThreshold

namespace BitWindows.Binary

/-- For every finite number of independent coordinates and every abelian
target, does joint additivity within each window of m or fewer binary
linear observations suffice on the integral lattice of k-variable tests? -/
def Sufficient (k m : ℕ) : Prop :=
  ∀ (J Y : Type) [Fintype J] [DecidableEq J] [AddCommGroup Y]
    (v : (Vec J → ℤ) → Y),
    (∀ l : List (Vec J), l.length ≤ m →
      ∃ A : (Vec J → ℤ) →+ Y, ∀ f : Vec J → ℤ,
        (system J).Test k f → (system J).depends l f → v f = A f) →
    ∃! A : (system J).lattice k →+ Y,
      ∀ f, ∀ h : (system J).Test k f, A (Bits.ofTest h) = v f

theorem upper {k m : ℕ} (hk : 1 ≤ k) (h : k+1 ≤ m) :
    Sufficient k m := by
  intro J Y _ _ _ v hv
  exact Bits.localToGlobal hk (fun l hl => hv l (le_trans hl h)) spanning (complete J)

theorem lower {k m : ℕ} (hk : 2 ≤ k) (h : m ≤ k) :
    ¬Sufficient k m := by
  intro suff
  obtain ⟨_,_,hw,hno⟩ := sharp k hk
  apply hno
  have hfull := suff (Option (Fin k)) F (mark (J := Fin k))
  apply ExistsUnique.exists
  apply hfull
  intro l hl
  obtain ⟨A,hA⟩ := hw l (le_trans hl h)
  exact ⟨A,fun f _ hf => hA f hf⟩

theorem threshold {k m : ℕ} (hk : 2 ≤ k) :
    Sufficient k m ↔ k+1 ≤ m := by
  constructor
  · intro h
    by_contra bad
    exact lower hk (by omega : m ≤ k) h
  · exact upper (by omega)

end BitWindows.Binary
