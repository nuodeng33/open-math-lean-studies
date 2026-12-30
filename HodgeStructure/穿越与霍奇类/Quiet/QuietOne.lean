import QuietRead

namespace QuietSlope
open Finset JointSlope
noncomputable section

variable {I : Type*} [Fintype I] {E : I → I → Prop} {w s t m u : I → ℝ}

open Filter Topology
variable {T : Type*}

structure Bounds (M : ℤ) (n : ℕ) (d : ℕ → ℤ) where
  p : ℝ
  q : ℝ
  A : ℝ
  B : ℝ
  C : ℝ
  f : ℝ
  g : ℝ
  L : ℝ
  K : ℝ
  hp : 0 < p
  hq : 0 < q
  hf : 0 ≤ discr p A f
  hg : 0 ≤ discr q C g
  he : 0 ≤ discr (p+q) (A+2*B+C) (f+g)
  hd : ∀ i, i < n → (d i : ℝ)^2 ≤ L^2 * wallEnergy p q A B C
  hn : discr (p+q) (A+2*B+C) (f+g) ≤ K*(p+q)^2
  hc : L^2 * K * (p+q)^4 < 4*(M:ℝ)^2

theorem onePoint {n : ℕ} (f : T → ℕ → ℤ) (x : Fin n → ℝ)
    (h : ∀ i, linearTest (f i) x ≤ 0) (S : Finset T)
    (hs : ∀ᶠ y in 𝓝 x, ∀ i, 0 < linearTest (f i) y → i ∈ S)
    {M : ℤ} (hM : 0 < M) (hx : x = fun j : Fin n => (M:ℝ)^j.val / (M:ℝ)^n)
    (hd : ∀ i, linearTest (f i) x = 0 → Nonempty (Bounds M n (f i))) :
    ∀ᶠ y in 𝓝 x, ∀ i, linearTest (f i) y ≤ 0 := by
  apply chamber f x h S hs hM hx
  intro i hi j hj
  obtain ⟨a⟩ := hd i hi
  have hc := sampleLinear hM n (f i) (hx ▸ hi)
  have hz := normalized hM (f i) n hc a.hp a.hq a.hf a.hg a.he a.hd a.hn a.hc j hj
  rwa [hz,abs_zero]

end
end QuietSlope
