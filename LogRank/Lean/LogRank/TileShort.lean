module

public import LogRank.TileShortLeast
public import LogRank.TileDualSpan

/-! The normalized minimum and its dual control on the minimizing
subspace. The exact version needs no factor two in the dual scaling. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Tile

open Matrix Finset
open scoped Classical
variable {n k t : ℕ} {X : Type} [Fintype X]

theorem short (V : Submodule ℝ (EuclideanSpace ℝ X)) {a : ℝ}
    (ha : 0 < a) (h : ¬ width V a) :
    ∃ (l : ℝ) (n : ℕ) (b : Fin n → EuclideanSpace ℝ X),
      0 < l ∧ l < a ∧ 0 < n ∧ width V l ∧ LinearIndependent ℝ b ∧
      (∀ i, b i ∈ V) ∧ (∀ i, integral (b i)) ∧ mass b ≤ 2*l^n := by
  obtain ⟨l,n,b,hl,hl',hn,hw,hi,hv,hb,he⟩ := short_exact V ha h
  exact ⟨l,n,b,hl,hl',hn,hw,hi,hv,hb,he.trans_le
    (le_mul_of_one_le_left (by positivity) (by norm_num))⟩

omit [Fintype X] in
private theorem integral_span (V : Submodule ℝ (EuclideanSpace ℝ X))
    (b : Fin n → EuclideanSpace ℝ X) (hv : ∀ i, b i ∈ V) (hb : ∀ i, integral (b i))
    (x : EuclideanSpace ℝ X) (hx : x ∈ Submodule.span ℤ (Set.range b)) :
    x ∈ V ∧ integral x := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    exact ⟨hv i,hb i⟩
  | zero => exact ⟨V.zero_mem,fun _ => ⟨0,by simp⟩⟩
  | add x y _ _ hx hy =>
    refine ⟨V.add_mem hx.1 hy.1, fun i => ?_⟩
    obtain ⟨m,hm⟩ := hx.2 i
    obtain ⟨n,hn⟩ := hy.2 i
    exact ⟨m+n,by simp [hm,hn]⟩
  | smul a x _ hx =>
    rw [← Int.cast_smul_eq_zsmul ℝ]
    refine ⟨V.smul_mem _ hx.1, fun i => ?_⟩
    obtain ⟨m,hm⟩ := hx.2 i
    exact ⟨a*m,by simp [hm]⟩

theorem short_dual_price (V : Submodule ℝ (EuclideanSpace ℝ X)) {l C : ℝ}
    (hl : 0 < l) (h : width V l) (b : Fin n → EuclideanSpace ℝ X)
    (hi : LinearIndependent ℝ b) (hv : ∀ i, b i ∈ V) (hb : ∀ i, integral (b i))
    (hm : mass b ≤ C*l^n) (w : Fin k → Submodule.span ℝ (Set.range b))
    (hw : ∀ i j, ∃ z : ℤ, inner ℝ (w i : EuclideanSpace ℝ X) (b j) = z)
    (hw' : LinearIndependent ℝ w) :
    1 ≤ C*l^k*mass w := by
  refine dual_span_price b hi hl ?_ hm w hw hw'
  intro t v hs hi'
  have hz (i) := integral_span V b hv hb _ (hs i)
  exact h v hi' (fun i => (hz i).1) (fun i => (hz i).2)

theorem short_dual (V : Submodule ℝ (EuclideanSpace ℝ X)) {l : ℝ}
    (hl : 0 < l) (h : width V l) (b : Fin n → EuclideanSpace ℝ X)
    (hi : LinearIndependent ℝ b) (hv : ∀ i, b i ∈ V) (hb : ∀ i, integral (b i))
    (hm : mass b ≤ 2*l^n) (w : Fin k → Submodule.span ℝ (Set.range b))
    (hw : ∀ i j, ∃ z : ℤ, inner ℝ (w i : EuclideanSpace ℝ X) (b j) = z)
    (hw' : LinearIndependent ℝ w) :
    1 ≤ mass (fun i => (2*l) • w i) := by
  by_cases h0 : k = 0
  · subst k
    simp [mass]
  rw [mass_scale,abs_of_pos (by positivity : 0 < 2*l),mul_pow]
  apply (short_dual_price V hl h b hi hv hb hm w hw hw').trans
  have hp : (2:ℝ) ≤ 2^k := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (by omega : 1 ≤ k)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp (by positivity))
    (mass_nonneg _)

theorem short_dual_exact (V : Submodule ℝ (EuclideanSpace ℝ X)) {l : ℝ}
    (hl : 0 < l) (h : width V l) (b : Fin n → EuclideanSpace ℝ X)
    (hi : LinearIndependent ℝ b) (hv : ∀ i, b i ∈ V) (hb : ∀ i, integral (b i))
    (hm : mass b = l^n) (w : Fin k → Submodule.span ℝ (Set.range b))
    (hw : ∀ i j, ∃ z : ℤ, inner ℝ (w i : EuclideanSpace ℝ X) (b j) = z)
    (hw' : LinearIndependent ℝ w) :
    1 ≤ mass (fun i => l • w i) := by
  rw [mass_scale,abs_of_pos hl]
  simpa only [one_mul] using short_dual_price V hl h b hi hv hb (C := 1)
    (by rw [hm,one_mul]) w hw hw'

end LogRank.Tile
