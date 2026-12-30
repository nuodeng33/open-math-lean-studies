import KSFullNativeExtend

namespace KSSurface
open Filter Topology KSRegular KSPin KSLocale KSStratum KSNative
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V Γ)
open KSLevel (Weight)
open KSSeed (Period)
open KSKoszul (Box Both)
open KSUniform (labels both)
open scoped Classical
variable {J M W : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup W] [Module ℂ W]
    {p : V} {i : ℤ} {A : Weight M} {D : V → J → M →+ M}
open KSPlane (Δ shift)
open KSTranslate (Transport)
variable {s : Slice J M W} {F : Transport M} {G : Transport W}

def actual (s : Slice J M W) := {z | (s.here z).Nonempty}

structure LocalSlot (s : Slice J M W) (A : Weight M) (i : ℤ) : Prop where
  localize : ∀ p, ∀ᶠ z in 𝓝 p, s.here z ⊆ s.here p
  split : ∃ t : W →ₗ[ℂ] M, (∀ y, t y ∈ A i) ∧ ∀ y, s.evaluate (t y)=y

variable [AddCommGroup J] {d : Δ → J}

def moves (s : Slice J M W) (d : Δ → J) :=
  ∀ a z j, j+d a ∈ s.here (shift a z) ↔ j ∈ s.here z

def slotCompat (s : Slice J M W) (F : Transport M) (G : Transport W) :=
  ∀ a z x, s.evaluate (F a z x)=G a z (s.evaluate x)

omit [AddCommGroup J] in
theorem readUniqueIn (u : LocalSlot s A i) (p : V) {j : J} (h : j ∈ s.here p) :
    ∀ᶠ z in 𝓝 p, z ∈ actual s → ∀ x, readIn s z x=s.evaluate (x j) := by
  filter_upwards [u.localize p] with z r b x
  obtain ⟨m,t⟩ := b
  have q := s.unique p (r t) h
  exact inAt s z (q ▸ t) x

omit [AddCommGroup J] in
theorem readUniqueOut (u : LocalSlot s A i) (p : V) {j : J} (h : j ∈ s.here p) :
    ∀ᶠ z in 𝓝 p, z ∈ actual s → ∀ x, readOut s z x=s.evaluate (x j) := by
  filter_upwards [u.localize p] with z r b x
  obtain ⟨m,t⟩ := b
  have q := s.unique p (r t) h
  exact outAt s z (q ▸ t) x

omit [AddCommGroup J] in
theorem emptyClose (u : LocalSlot s A i) (p : V) (h : p ∉ actual s) :
    ∀ᶠ z in 𝓝 p, z ∉ actual s :=
  (u.localize p).mono fun _ t h' => h (Set.Nonempty.mono t h')

theorem absent (m : moves s d) (a : Δ) (z : V) (h : z ∉ actual s) : shift a z ∉ actual s := by
  rintro ⟨j,v⟩
  exact h ⟨j-d a,(m a z _).mp (by rw [sub_add_cancel];exact v)⟩

end
end KSSurface