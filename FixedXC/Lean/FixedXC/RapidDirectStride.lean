module

public import FixedXC.RapidDirectCost
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.Order.Archimedean.Basic

/-! A fixed separation factor greater than one suffices. Split the complete
ordered list into congruence classes and use the direct estimate in each. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace FixedXC.Direct

open PolygonXC PolygonXC.Share

variable {n m r s : ℕ} {Q : ℝ} {A : Fin n → Row r} {J : Type}

theorem cost_mono (r : ℕ) (h : m ≤ n) : cost r m ≤ cost r n := by
  have hs := Nat.sqrt_le_sqrt h
  have hl := Nat.clog_mono_right 2 hs
  simp only [cost, maskCount, height]
  gcongr

private theorem far (h : Rapid Q A) (hQ : 1 < Q)
    {a b : Fin r} (hab : a < b) (l : ℕ) (i j : Fin n) (hij : i.val + l ≤ j.val) :
    Q^l * (A i b / A i a) ≤ A j b / A j a := by
  have hp := zero_lt_one.trans hQ
  have step {x y} (hxy : x < y) : Q * (A x b / A x a) ≤ A y b / A y a := by
    have hx := h.1 x a
    have hy := h.1 y a
    field_simp
    linarith only [h.2 x y hxy a b hab]
  induction l generalizing j with
  | zero =>
    rw [pow_zero, one_mul]
    rcases (show i ≤ j from hij).eq_or_lt with rfl | lt
    · exact le_rfl
    · exact (le_mul_of_one_le_left (div_pos (h.1 _ _) (h.1 _ _)).le hQ.le).trans (step lt)
  | succ l ih =>
    let z : Fin n := ⟨i.val+l, by omega⟩
    have hz : z < j := Fin.lt_def.mpr (by dsimp [z]; omega)
    rw [pow_succ', mul_assoc]
    exact (mul_le_mul_of_nonneg_left (ih z le_rfl) hp.le).trans (step hz)

/-- An interleaved subsequence amplifies all coordinate ratios simultaneously. -/
theorem spaced (h : Rapid Q A) (hQ : 1 < Q)
    (e : Fin m → Fin n) (he : ∀ i j, i < j → (e i).val + s ≤ (e j).val)
    {K : ℝ} (hK : K ≤ Q^s) : Rapid K (A ∘ e) := by
  refine ⟨fun i ↦ h.1 _, fun i j hij a b hab ↦ ?_⟩
  have hc := (mul_le_mul_of_nonneg_right hK (div_pos (h.1 (e i) b) (h.1 (e i) a)).le).trans
    (far h hQ hab s (e i) (e j) (he i j hij))
  have hi := h.1 (e i) a
  have hj := h.1 (e j) a
  field_simp at hc
  simp only [Function.comp_apply]
  linarith only [hc]

/-- Assemble dictionaries for the disjoint colour classes without multiplying
the number of inequalities by the number of rows. -/
private theorem coloured (c : Fin n → Fin s) (M : Fin n → J → ℝ) (w : ℕ)
    (h : ∀ b : Fin s, Width (fun i : {i // c i = b} ↦ M i.val) w) : Width M (s*w) := by
  choose U hu he using h
  let D : Dictionary (Fin n) (Fin s × Fin w) :=
    { row := fun i z ↦ if h : c i = z.1 then U z.1 ⟨i,h⟩ z.2 else 0
      nn := by intro i z; split; exact hu _ _ _; exact le_rfl }
  apply D.width (by simp)
  intro j
  choose v hv hw using fun b ↦ he b j
  refine ⟨fun z ↦ v z.1 z.2, fun _ ↦ hv _ _, fun i ↦ ?_⟩
  rw [Fintype.sum_prod_type, Finset.sum_eq_single_of_mem (c i) (Finset.mem_univ _)]
  · simpa [D] using hw (c i) ⟨i,rfl⟩
  · intro b _ hb
    simp [D, Ne.symm hb]

theorem width_stride (h : Rapid Q A) (hr : 0 < r) (hQ : 1 < Q) (hs : 0 < s)
    (hg : (jump r : ℝ) * jump r ≤ Q^s) (M : Fin n → J → ℝ) (hn : ∀ i j, 0 ≤ M i j)
    (he : ∀ j, ∃ c : Row r, ∀ i, M i j = eval (A i) c) : Width M (s * cost r n) := by
  let c : Fin n → Fin s := fun i ↦ ⟨i.val % s, Nat.mod_lt _ hs⟩
  apply coloured c
  intro b
  let T := Finset.univ.filter (fun i ↦ c i = b)
  let e := T.orderEmbOfFin rfl
  have hb (i : Fin T.card) : c (e i) = b :=
    (Finset.mem_filter.mp (T.orderEmbOfFin_mem rfl i)).2
  have hgap (i j : Fin T.card) (hij : i < j) : (e i).val + s ≤ (e j).val := by
    have hlt := Fin.lt_def.mp (e.strictMono hij)
    have hmod : (e i).val ≡ (e j).val [MOD s] :=
      congrArg Fin.val ((hb i).trans (hb j).symm)
    have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) ((Nat.modEq_iff_dvd' hlt.le).mp hmod)
    omega
  have hpart : Width (M ∘ e) (cost r T.card) := by
    apply width (spaced h hQ e hgap hg) hr (jump_gt r) (jump_large r) (jump_square r)
      _ (fun _ ↦ hn _)
    intro j
    obtain ⟨u,hu⟩ := he j
    exact ⟨u,fun _ ↦ hu _⟩
  have hc : T.card ≤ n := (Finset.card_le_univ _).trans (Fintype.card_fin _).le
  obtain ⟨U, hu, hu'⟩ := hpart.pad (cost_mono r hc)
  have inv (i : {i // c i = b}) : ∃ j, e j = i.val := by
    change i.val ∈ Set.range e
    rw [Finset.range_orderEmbOfFin]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.property⟩
  choose g hg' using inv
  refine ⟨U ∘ g, fun _ ↦ hu _, fun j ↦ ?_⟩
  obtain ⟨v,hv,hh⟩ := hu' j
  exact ⟨v, hv, fun i ↦ (congrArg (fun a ↦ M a j) (hg' i)).symm.trans (hh (g i))⟩

/-- The stride depends on the rank and the prescribed ratio, uniformly over
all samples and all nonnegative tests on them. -/
theorem stride_exists (r : ℕ) (hQ : 1 < Q) :
    ∃ s : ℕ, 0 < s ∧ (jump r : ℝ) * jump r ≤ Q^s := by
  have h₁ := (jump_gt r).le
  obtain ⟨a, _, ha⟩ := exists_nat_pow_near (one_le_mul_of_one_le_of_one_le h₁ h₁) hQ
  exact ⟨a+1, Nat.succ_pos _, ha.le⟩

end FixedXC.Direct
