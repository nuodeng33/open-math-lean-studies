import WindowLength

namespace ThickWindow

/-- A choice of the exact rows for each gap and the lift of the incoming map.
The modules may vary with the window. -/
structure Comparison {R : Type*} [CommRing R] (s : R)
    (e : ℕ → ℕ) (r m n : ℕ) where
  A : ℕ → Type
  B : ℕ → Type
  C : ℕ → Type
  P : ℕ → Type
  Q : ℕ → Type
  U : ℕ → Type
  V : ℕ → Type
  W : ℕ → Type
  T : ℕ → Type
  Z : ℕ → Type
  [aG : ∀ i, AddCommGroup (A i)]
  [bG : ∀ i, AddCommGroup (B i)]
  [cG : ∀ i, AddCommGroup (C i)]
  [pG : ∀ i, AddCommGroup (P i)]
  [qG : ∀ i, AddCommGroup (Q i)]
  [uG : ∀ i, AddCommGroup (U i)]
  [vG : ∀ i, AddCommGroup (V i)]
  [wG : ∀ i, AddCommGroup (W i)]
  [tG : ∀ i, AddCommGroup (T i)]
  [zG : ∀ i, AddCommGroup (Z i)]
  data : ∀ u, u+n ≤ m →
    (∀ i : Fin r, e i ≤ u ∨ u+n ≤ e i) →
    Diagram (A u) (B u) (C u) (P u) (Q u) (U u) (V u) (W u) (T u) (Z u)
  preimage : ∀ u, A u → Fin r → R
  cycles : ∀ u x, closed (fun i : Fin r => e i) s m (fun i => s * preimage u x i)
  covers : ∀ u hu gap x z, closed (fun i : Fin r => e i) s (u+n) z →
    agree s (n-1) (preimage u x) z → ∃ v, (data u hu gap).w v = (data u hu gap).i x

attribute [instance] Comparison.aG Comparison.bG Comparison.cG Comparison.pG
   Comparison.qG Comparison.uG Comparison.vG Comparison.wG Comparison.tG Comparison.zG

variable {R : Type*} [CommRing R] [IsDomain R] {s : R} {e : ℕ → ℕ} {r m n : ℕ}
   (C : Comparison s e r m n)

theorem occupy (hs : s ≠ 0)
    (ob : ∀ u h g, ¬ Function.Surjective (C.data u h g).r) :
    Hits e r m n := by
  intro u hu
  by_contra h
  have hg (i : Fin r) : e i ≤ u ∨ u+n ≤ e i := by
    have hi : ¬ (u < e i ∧ e i < u+n) := fun a => h ⟨i,i.isLt,a⟩
    omega
  exact ob u hu hg (missing (C.data u hu hg) (fun i : Fin r => e i)
    hs hu hg (C.preimage u) (C.cycles u) (C.covers u hu hg))

theorem estimate (hs : s ≠ 0)
    (ob : ∀ u h g, ¬ Function.Surjective (C.data u h g).r)
    (hn : 2 ≤ n) (b : ℕ) (hb : b ≤ m) (size : ℕ)
    (bound : tot (fun j => min b (e j) - (b - (m-e j))) r ≤ size) :
    b*(m-b) ≤ (n-1)*(size + min b (m-b)) := by
  exact thickness (occupy C hs ob) hn b hb size bound

end ThickWindow
