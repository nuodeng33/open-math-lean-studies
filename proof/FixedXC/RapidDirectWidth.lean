module

public import FixedXC.Peeling
public import FixedXC.RapidDirectMasks
public import Mathlib.Data.Nat.Sqrt
public import PolygonXC.Planar

/-! Direct width bounds on a complete rapidly separated input.
All interior rows of the bands are used, and only the guards and the final
incomplete square are handled by the identity dictionary. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace FixedXC.Direct

open PolygonXC

variable {n t r : ℕ} {K : ℝ} {A : Fin n → Row r} {J : Type}

/-- An explicit bound with a base-two integer logarithm. -/
def cost (r n : ℕ) : ℕ :=
  let t := Nat.sqrt n
  t * (maskCount r t * (r*r) * (2*r+3) + r*(r+1) + 4)

private theorem identity_width (M : Fin n → J → ℝ) (hn : ∀ i j, 0 ≤ M i j) :
    Width M n := by
  refine ⟨fun i k ↦ if i = k then 1 else 0, fun i k ↦ ?_,
    fun j ↦ ⟨fun i ↦ M i j, fun i ↦ hn i j, fun i ↦ by simp [ite_mul]⟩⟩
  by_cases hik : i = k <;> simp [hik]

private theorem restore {I : Type} [Fintype I] {m : ℕ}
    (M : Fin n → J → ℝ) (hn : ∀ i j, 0 ≤ M i j) (f : I → Fin n)
    (hi : Function.Injective f) (hw : Width (M ∘ f) m) :
    Width M (m + (n - Fintype.card I)) := by
  classical
  let S := Finset.univ.image f
  let g := Sᶜ.orderEmbOfFin rfl
  have hs : Sᶜ.card = n - Fintype.card I := by
    have he := Finset.card_compl_add_card S
    have hc : S.card = Fintype.card I := by simp [S, Finset.card_image_of_injective _ hi]
    rw [hc, Fintype.card_fin] at he
    omega
  have hcover (i) : (∃ x, f x = i) ∨ ∃ y, g y = i := by
    by_cases h : i ∈ S
    · obtain ⟨x, _, hx⟩ := Finset.mem_image.mp h
      exact Or.inl ⟨x,hx⟩
    · right
      change i ∈ Set.range g
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_compl.mpr h
  have h := stitch f g hcover hw (identity_width (M ∘ g) (fun _ ↦ hn _))
  rwa [hs] at h

private theorem inside_square (ht : t = Nat.sqrt n) (htwo : 2 ≤ t) :
    t * (t-2 + 2) ≤ n := by
  rw [Nat.sub_add_cancel htwo, ht]
  exact Nat.sqrt_le n

private theorem total_le (ht : t = Nat.sqrt n) (htwo : 2 ≤ t) (r : ℕ) :
    budget t (t-2) r (maskCount r t) + (n - t*(t-2)) ≤ cost r n := by
  have hs : n ≤ t*t+t+t := ht.symm ▸ Nat.sqrt_le_add n
  have hm : t*(t-2) + t*2 = t*t := by rw [← Nat.mul_add, Nat.sub_add_cancel htwo]
  have hrest : n - t*(t-2) ≤ 4*t := by omega
  calc
    _ ≤ budget t t r (maskCount r t) + 4*t := by
      apply Nat.add_le_add _ hrest
      unfold budget
      gcongr
      exact Nat.sub_le _ _
    _ = cost r n := by
      unfold budget cost
      rw [← ht]
      ring

/-- A dictionary common to all nonnegative columns with a shared
rapid factor. The column set is unrestricted. -/
theorem width (h : Rapid (K*K) A) (hr : 0 < r) (hK : 1 < K)
    (hs : 4*r ≤ K*K) (hd : 2*(r:ℝ)*r ≤ K)
    (M : Fin n → J → ℝ) (hn : ∀ i j, 0 ≤ M i j)
    (he : ∀ j, ∃ c : Row r, ∀ i, M i j = eval (A i) c) :
    Width M (cost r n) := by
  let t := Nat.sqrt n
  by_cases htwo : 2 ≤ t
  · let e := Fin.castLEOrderEmb (inside_square (n := n) (t := t) rfl htwo)
    let B := Bands.consecutive t (t-2)
    let f : Grid t (t-2) → Fin n := fun x ↦ e (B.atRow x.1 x.2)
    have hi : Function.Injective f := e.injective.comp B.inj
    have hA : Rapid (K*K) (A ∘ e) :=
      ⟨fun _ ↦ h.1 _, fun _ _ hij ↦ h.2 _ _ (e.strictMono hij)⟩
    obtain ⟨masks⟩ := masks t r hr
    have hpart : Width (M ∘ f) (budget t (t-2) r (maskCount r t)) := by
      apply compress_width B masks hA hr (maskCount_pos t r hr) hK hs hd (M ∘ e) (fun _ ↦ hn _)
      intro j
      obtain ⟨c,hc⟩ := he j
      exact ⟨c,fun _ ↦ hc _⟩
    apply (restore M hn f hi hpart).pad
    simpa [Grid] using total_le (n := n) (t := t) rfl htwo r
  · apply (identity_width M hn).pad
    have ht : t*t ≤ t := (Nat.mul_le_mul_left t (show t ≤ 1 by omega)).trans_eq (Nat.mul_one t)
    have hs : n ≤ t*t+t+t := Nat.sqrt_le_add n
    have hu : n ≤ t*4 := by omega
    exact hu.trans (Nat.mul_le_mul_left t (Nat.le_add_left _ _))

end FixedXC.Direct
