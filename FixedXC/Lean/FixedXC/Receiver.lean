module

public import FixedXC.Steady
public import FixedXC.Peak

/-! The correction and the rescaled child remainder stay nonnegative.
Their sum is exactly the residual on the receiving rows. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace FixedXC.Power

open PolygonXC.Share
open PolygonXC.Share.Dictionary

variable {X : Type} {r t k b : ℕ} {K : ℝ}
  {U V : Fin t → Row r} {A : Fin t → X → Row r} {p q : Fin r}

abbrev Fix (r : ℕ) := Calm r ⊕ Atom r

theorem WideLabel.reduce [Nonempty X] (d : WideLabel U V A K p q)
    (g : Guarded U V A K) (hk : 1 < K) (hl : 4*r ≤ K*K) (hK : 2*r ≤ K)
    {i a : Fin t} (hne : i ≠ a) (f : X → X) (R : X → Prop) (u : X → ℝ)
    (hu : ∀ x, 0 ≤ u x) (hc : ∀ x, R x → u x ≤ d.w i x / d.w a (f x)) :
    ∃ D : Dictionary X (Fix r), ∀ c : Row r,
      Major (U a) c p → Major (V a) c q → Steady (U i) (V i) c →
      (∀ x, 0 ≤ eval (A i x) c) →
      On D R (fun x => eval (A i x) c - u x * eval (A a (f x)) c) := by
  classical
  let B x := if R x then u x else 0
  let Z x j := B x * A a (f x) j
  have hz (x j) : 0 ≤ Z x j := by
    have h : 0 ≤ B x := by unfold B; split; exact hu _; exact le_rfl
    exact mul_nonneg h (g.pos _ _ _).le
  have bound (x) : B x ≤ d.w i x / d.w a (f x) := by
    unfold B
    split
    · exact hc _ ‹_›
    · exact (div_pos (d.pos _ _) (d.pos _ _)).le
  have cmp (x j) {z : ℝ} (h : 0 < z) :
      K * (Z x j * z) ≤ K * (d.w i x / d.w a (f x) * A a (f x) j * z) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (bound x) (g.pos _ _ _).le) h.le) (zero_le_one.trans hk.le)
  have eq (c : Row r) (x : X) (hx : R x) :
      eval (A i x) c - u x * eval (A a (f x)) c = eval (A i x) c - eval (Z x) c := by
    simp [eval,Z,B,hx,Finset.mul_sum,mul_assoc]
  rcases lt_or_gt_of_ne hne with hi|hi
  · obtain ⟨D,hD⟩ := g.reduce hk hl hK i p q _ _ (g.left a) (g.right a) Z hz
      (fun x j => (cmp x j (env_pos (g.left a) (g.right a) p q j)).trans (d.lo i a hi x (f x) j))
    exact ⟨D,fun c hp hq hs hn => (On.of_rep (hD c hp hq hs hn) R).congr (eq c)⟩
  · obtain ⟨D,hD⟩ := g.reduce hk hl hK i q p _ _ (g.right a) (g.left a) Z hz
      (fun x j => (cmp x j (env_pos (g.right a) (g.left a) q p j)).trans (d.hi a i hi (f x) x j))
    exact ⟨D,fun c hp hq hs hn => (On.of_rep (hD c hq hp hs hn) R).congr (eq c)⟩

abbrev Receiver (r b : ℕ) := Fix r ⊕ Fin b

theorem WideLabel.receiver [Nonempty X] (d : WideLabel U V A K p q)
    (g : Guarded U V A K) (hk : 1 < K) (hl : 4*r ≤ K*K) (hK : 2*r ≤ K)
    (i a : Fin t) (T : Fin t → Tile X b) (tag : X → Fin k) (R : X → Prop)
    (H : ∀ j, Peak (T j).weight (d.w j) tag R) :
    ∃ D : Dictionary X (Receiver r b), ∀ (c : Row r) (v : Row k),
      On (T a).aux R (fun x => eval (A a x) c - (T a).weight x * v (tag x)) →
      Major (U a) c p → Major (V a) c q → (i ≠ a → Steady (U i) (V i) c) →
      (∀ x, 0 ≤ eval (A i x) c) →
      On D R (fun x => eval (A i x) c - (H i).weight x * ((H a).scale (tag x) * v (tag x))) := by
  by_cases hi : i = a
  · subst i
    refine ⟨(blank _ (Fix r)).join (T a).aux,fun c v h _ _ _ _ => ?_⟩
    exact (h.right _).congr (fun x _ => by rw [(H a).recover v])
  let rate := (H i).ratio (H a)
  have hrate (x) : 0 ≤ rate x := ((H i).ratio_pos (H a) (T i).pos (d.pos a) x).le
  obtain ⟨D,hD⟩ := d.reduce g hk hl hK hi (H a).rep R rate hrate
    ((H i).ratio_bound (H a) (d.pos a))
  let E := pull (T a).aux (H a).rep rate hrate
  refine ⟨D.join E,fun c v h hp hq hs hn => ?_⟩
  have h₁ := hD c hp hq (hs hi) hn
  have h₂ := h.lift (S := R) (H a).rep (H a).inside rate hrate
  refine (h₁.add h₂).congr ?_
  intro x hx
  dsimp only [rate]
  rw [(H i).replace (H a) (d.pos a) v x hx]
  ring

end FixedXC.Power
