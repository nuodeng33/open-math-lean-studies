module

public import PolygonXC.SelectBlocks
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation

/-! Add a representation on the selected rows to one on their sorted complement. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace PolygonXC.Selection

private lemma append_nonneg {r s : ℕ} {u : Fin r → ℝ} {v : Fin s → ℝ}
    (hu : ∀ k, 0 ≤ u k) (hv : ∀ k, 0 ≤ v k) :
    ∀ k, 0 ≤ Fin.append u v k := by
  intro k
  refine Fin.addCases (fun i => ?_) (fun j => ?_) k
  · rw [Fin.append_left]
    exact hu i
  · rw [Fin.append_right]
    exact hv j

private lemma join {A B I J : Type} {M : I → J → ℝ} {r s : ℕ} (f : A → I) (g : B → I)
    (cover : ∀ i, (∃ a, f a = i) ∨ ∃ b, g b = i)
    (hf : Width (fun a => M (f a)) r) (hg : Width (fun b => M (g b)) s) :
    Width M (r + s) := by
  obtain ⟨U, hu, hU⟩ := hf
  obtain ⟨V, hv, hV⟩ := hg
  have source (i : I) : ∃ q : A ⊕ B, Sum.elim f g q = i := by
    rcases cover i with ⟨a, ha⟩ | ⟨b, hb⟩
    · exact ⟨.inl a, ha⟩
    · exact ⟨.inr b, hb⟩
  choose src hsrc using source
  let W : A ⊕ B → Fin (r + s) → ℝ :=
    Sum.elim (fun a => Fin.append (U a) 0) (fun b => Fin.append 0 (V b))
  have hw : ∀ q, ∀ k, 0 ≤ W q k := by
    rintro (a | b)
    · exact append_nonneg (hu a) (fun _ => le_rfl)
    · exact append_nonneg (fun _ => le_rfl) (hv b)
  refine ⟨W ∘ src, fun i => hw (src i), fun j => ?_⟩
  obtain ⟨c, hc, he⟩ := hU j
  obtain ⟨d, hd, he'⟩ := hV j
  have rep (q : A ⊕ B) : M (Sum.elim f g q) j = ∑ k, W q k * Fin.append c d k := by
    cases q with
    | inl a => simpa [W, Fin.sum_univ_add] using he a
    | inr b => simpa [W, Fin.sum_univ_add] using he' b
  refine ⟨Fin.append c d, append_nonneg hc hd, fun i => ?_⟩
  exact (congrArg (fun t => M t j) (hsrc i).symm).trans (rep (src i))

theorem trivial_width {n : ℕ} (x y : Fin n → ℝ) : Width (lowerSlack x y) n := by
  refine ⟨fun i k => if k = i then 1 else 0, ?_, fun l => ?_⟩
  · intro i k
    by_cases hki : k = i <;> simp [hki]
  · exact ⟨fun k => lowerSlack x y k l, l.2, fun i => by simp⟩

private lemma subchain {n q : ℕ} {x y : Fin n → ℝ} (h : Chain x y) (g : Fin q ↪o Fin n) :
    Chain (x ∘ g) (y ∘ g) :=
  ⟨h.mono.comp g.strictMono, fun i j k hij hjk =>
    h.turn (g i) (g j) (g k) (g.strictMono hij) (g.strictMono hjk)⟩

/-- The subchain may have additional valid supporting lines. Restrict the column
representation to the lines already valid on the whole input. -/
private lemma restrict_columns {n q r : ℕ} {x y : Fin n → ℝ} (g : Fin q → Fin n)
    (h : Width (lowerSlack (x ∘ g) (y ∘ g)) r) :
    Width (fun i => lowerSlack x y (g i)) r := by
  obtain ⟨U, hU, hc⟩ := h
  exact ⟨U, hU, fun l => hc ⟨l.1, fun i => l.2 (g i)⟩⟩

/-- Remove exactly the middle blocks, keeping the original order on all other rows.
Any width bound on the smaller chain can then be extended to the original chain. -/
theorem step (hb : BlockBound) {n m k : ℕ} {x y s : Fin n → ℝ} {b : Samples n m k}
    (h : Chain x y) (hs : Supports x y s) (hB : Spread x s b) :
    ∃ (q : ℕ) (X Y : Fin q → ℝ), q + k * (m + 2) = n ∧ Chain X Y ∧
      ∀ r : ℕ, Width (lowerSlack X Y) r →
        Width (lowerSlack x y) (m + 2 + 12 * k + 12 + r) := by
  classical
  let f (u : Fin k × Fin (m + 2)) := b u.1 2 u.2
  let A := Finset.univ.image f
  let g := Aᶜ.orderEmbOfFin rfl
  have hcount : A.card = k * (m + 2) := by
    unfold A
    rw [Finset.card_image_of_injective _ (middle_injective hB)]
    simp
  have hsum := Finset.card_compl_add_card A
  rw [hcount, Fintype.card_fin] at hsum
  refine ⟨Aᶜ.card, x ∘ g, y ∘ g, hsum, subchain h g, fun r hw => ?_⟩
  have hc (i : Fin n) : (∃ a, f a = i) ∨ ∃ j, g j = i := by
    by_cases hi : i ∈ A
    · obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hi
      exact Or.inl ⟨a, ha⟩
    · right
      change i ∈ Set.range g
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_compl.mpr hi
  exact join f g hc (hb n m k x y s b h hs hB) (restrict_columns g hw)

end PolygonXC.Selection
