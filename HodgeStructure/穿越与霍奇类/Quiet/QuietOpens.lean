import QuietWall

namespace QuietSlope
open Finset JointSlope
noncomputable section

variable {I : Type*} [Fintype I] {E : I → I → Prop} {w s t m u : I → ℝ}

open Filter Topology
variable {X T : Type*} [TopologicalSpace X]

structure Data (M : ℤ) (n : ℕ) (L : ℝ) where
  d : ℕ → ℤ
  p : ℝ
  q : ℝ
  A : ℝ
  B : ℝ
  C : ℝ
  f : ℝ
  g : ℝ
  hp : 0 < p
  hq : 0 < q
  hf : 0 ≤ discr p A f
  hg : 0 ≤ discr q C g
  he : 0 ≤ discr (p+q) (A+2*B+C) (f+g)
  hd : ∀ i, i < n → (d i : ℝ)^2 ≤ L^2 * wallEnergy p q A B C
  hc : L^2 * ((p+q)^2 * discr (p+q) (A+2*B+C) (f+g)) < 4*(M:ℝ)^2
  vanishes : code M d n = 0

theorem clears {M : ℤ} {n : ℕ} {L : ℝ} (hM : 0 < M) (a : Data M n L) :
    ∀ i, i<n → a.d i=0 :=
  singleSample hM a.d n a.vanishes a.hp a.hq a.hf a.hg a.he a.hd a.hc

theorem finiteNear {x : X} (f : T → X → ℝ) (h : ∀ i, f i x ≤ 0)
    (hc : ∀ i, ContinuousAt (f i) x)
    (hu : ∀ i, f i x = 0 → ∀ y, f i y = 0)
    (S : Finset T) (hs : ∀ᶠ y in 𝓝 x, ∀ i, 0 < f i y → i ∈ S) :
    ∀ᶠ y in 𝓝 x, ∀ i, f i y ≤ 0 := by
  have h0 : ∀ᶠ y in 𝓝 x, ∀ i : S, f i y ≤ 0 := by
    apply eventually_all.mpr
    intro i
    rcases lt_or_eq_of_le (h i) with ht|he
    · exact ((hc i).eventually_lt_const ht).mono fun _ h' => h'.le
    · exact Eventually.of_forall (fun y => (hu _ he y).le)
  exact (h0.and hs).mono (fun _ hh i => not_lt.mp fun hf => hf.not_ge (hh.1 ⟨i,hh.2 i hf⟩))

theorem openSample {x : X} (f : T → X → ℝ) (h : ∀ i, f i x ≤ 0)
    (hc : ∀ i, ContinuousAt (f i) x)
    (S : Finset T) (hs : ∀ᶠ y in 𝓝 x, ∀ i, 0 < f i y → i ∈ S)
    {M : ℤ} {n : ℕ} {L : ℝ} (hM : 0 < M)
    (hd : ∀ i, f i x = 0 → ∃ a : Data M n L, (∀ j, j<n → a.d j=0) → ∀ y, f i y = 0) :
    ∀ᶠ y in 𝓝 x, ∀ i, f i y ≤ 0 := by
  apply finiteNear f h hc _ S hs
  intro i he
  obtain ⟨a,ha⟩ := hd i he
  exact ha (clears hM a)

end
end QuietSlope
