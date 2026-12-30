import KSFinalDbQuotient

namespace KSFinal
namespace DoubleSource

open HodgeWidth UniversalSource AnySource

variable {G : Type*} [AddCommGroup G]

/-- After dividing out all roots on active factors, one sees only
finite fundamental groups. In type A a generator vanishes. Every
other active factor has order at most four and loses a nonzero element. -/
inductive FromCenters (G : Type*) [AddCommGroup G] : G → Prop where
  | nil : FromCenters G 0
  | add {x y} : FromCenters G x → FromCenters G y → FromCenters G (x+y)
  | seriesA {F : Type} [AddCommGroup F] (q : F →+ G) (h : F) (e : q h = 0)
      (all : ∀ x, ∃ k : ℤ, x = k • h) (x : F) : FromCenters G (q x)
  | small {F : Type} [AddCommGroup F] [Finite F] (q : F →+ G)
      (card : Nat.card F ≤ 4) (nz : ∃ h, h ≠ 0 ∧ q h = 0) (x : F) :
      FromCenters G (q x)

theorem kill {x : G} (h : FromCenters G x) : (2 : ℕ) • x = 0 := by
  induction h with
  | nil => exact smul_zero _
  | add _ _ a b => rw [smul_add,a,b,add_zero]
  | seriesA q y e all x => rw [cyclic_image q y e all x,smul_zero]
  | small q c k x => exact small_image q c k x

variable {ι κ α : Type*} [Finite ι] {S Y : Set (Vec ι)}
    {g : ι → κ} {t : Tests α ι}

theorem twice (p : Paired Y) (s : Signs Y) (h : Rich g Y) {x : Vec ι}
    (r : FromCenters _ (residue g Y p x)) :
    Reach Y ((2 : ℕ) • x) := by
  apply (exactness p s h (pure_twice x)).mp
  rw [map_nsmul]
  exact kill r

theorem every_or_even (p : Paired Y) (s : Signs Y) (h : Rich g Y) {x : Vec ι}
    (r : FromCenters _ (residue g Y p x)) :
    (∀ k : ℕ, Reach Y (k • x)) ∨ (∀ k : ℕ, Reach Y (k • x) ↔ 2 ∣ k) := by
  have a := twice p s h r
  have b := (span_iff p).mpr ⟨2,by decide,a⟩
  obtain ⟨d,hd,q⟩ := divides p b
  have e : d ∣ 2 := (q 2).mp a
  rcases Nat.dvd_prime Nat.prime_two |>.mp e with odd|even
  · subst d
    exact .inl (fun k => (q k).mpr (one_dvd k))
  subst d
  exact .inr q

/-- The only geometric input here is the list of fundamental-group
images for the active projections of an integral target. -/
theorem alternatives (S : Set (Vec ι)) (t : Tests α ι)
    (b : ∀ a, g (t.l a) = g (t.r a)) (x : Vec ι)
    (factor : Known (letters S (blocks g) t) (lift x) →
      FromCenters _ (residue g _ (pairs (S := S) (blocks g) t) x)) :
    (∀ k : ℕ, 0 < k → ∀ n, ¬ Occurs S (blocks g) t n (k • x)) ∨
    (∀ k : ℕ, ∃ n, Occurs S (blocks g) t n (k • x)) ∨
    (∀ k : ℕ, (∃ n, Occurs S (blocks g) t n (k • x)) ↔ 2 ∣ k) := by
  by_cases a : Known (letters S (blocks g) t) (lift x)
  · right
    rcases every_or_even (pairs _ t) (signs _ t) (rich S t b) (factor a) with u|e
    · exact .inl (fun k => (feasible _ _ _).mpr (u k))
    exact .inr (fun k => (feasible _ _ _).trans (e k))
  exact .inl (fun k hk n w => a ((span_iff (pairs _ t)).mpr
    ⟨k,hk,(feasible _ _ _).mp ⟨n,w⟩⟩))

end DoubleSource
end KSFinal
