module

public import TensorFrontiers.TR19.Reduction.Values
public import TensorFrontiers.TR19.Reduction.Trace

/-! A sharp average over basis tuples forces equality at every unit tuple. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace TensorFrontiers.TR19

open Pencil Square Hurwitz
open scoped Matrix

variable {a k p q d : ℕ}

namespace Reduction

open Extension

variable {n : Fin d → ℕ}

def dir (b : Index n) : Inputs n := fun i => basis (b i)

theorem unit_dir (b : Index n) : unitInputs n (dir b) := fun i => vs_basis (b i)

theorem value_dir {E : Type} [AddCommMonoid E] [Module ℝ E]
    (f : Index n → E) (b : Index n) : value n f (dir b) = f b := by
  have h : coord (dir b) b = 1 := Finset.prod_eq_one fun i _ => by simp [dir,basis]
  rw [value, Finset.sum_eq_single b, h,one_smul]
  · intro j _ hj
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hj
    have hz : coord (dir b) j = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [dir,basis,hi])
    rw [hz,zero_smul]
  · simp

theorem shape_card (L : List ℕ) : Fintype.card (Index (shape L)) = L.prod := by
  induction L with
  | nil =>
    let j : Index (shape []) := fun i => Fin.elim0 i
    exact Fintype.card_eq_one_iff.mpr ⟨j,fun _ => funext fun i => Fin.elim0 i⟩
  | cons a L ih =>
    change Fintype.card (Index (prepend a (shape L))) = _
    rw [← Fintype.card_congr (idx a (shape L)), Fintype.card_prod,
      Fintype.card_fin, ih, List.prod_cons]

theorem linear_frob (f : Fin a → Tensor n) :
    Quadratic (fun u : V a => frobSq n (∑ i, u i • f i)) := by
  apply Quadratic.sum (s := fun j u => ((∑ i, u i • f i) j)^2)
  intro j
  apply Quadratic.sq (fun u => (∑ i, u i • f i) j)
  intro x y t
  simp [Finset.sum_apply, add_mul, mul_assoc, Finset.mul_sum, Finset.sum_add_distrib]

theorem saturate_one (f : Fin a → Tensor n) {C : ℝ}
    (hb : ∀ u : V a, vecSq u = 1 → frobSq n (∑ i, u i • f i) ≤ C)
    (he : ∀ i, frobSq n (f i) = C)
    (u : V a) (hu : vecSq u = 1) : frobSq n (∑ i, u i • f i) = C := by
  let q := fun x : V a => C * vecSq x - frobSq n (∑ i, x i • f i)
  have hq : Quadratic q := (Quadratic.vs.mul C).sub (linear_frob f)
  have hn (x : V a) : 0 ≤ q x := by
    by_cases hx : x = 0
    · rw [hx,hq.zero]
    obtain ⟨s,y,_,hy,rfl⟩ := unit_scale x hx
    rw [hq.smul]
    apply mul_nonneg (sq_nonneg _)
    exact sub_nonneg.mpr ((hb y hy).trans_eq (by rw [hy,mul_one]))
  have ht : ∑ i, q (basis i) ≤ 0 := by
    have hi (i : Fin a) : q (basis i) = 0 := by
      have hz : ∑ j, (basis i) j • f j = f i := by
        simp [basis,Pi.single_apply,ite_smul]
      simp [q,hz,he]
    simp [hi]
  have heq := hq.zero_of_trace hn ht u
  exact (sub_eq_zero.mp heq).symm.trans (by rw [hu,mul_one])

theorem sum_cap {m : Fin d → ℕ} {L : List ℕ} (f : Index (shape L) → Tensor m)
    {C : ℝ} (hb : ∀ x, unitInputs (shape L) x → frobSq m (value (shape L) f x) ≤ C) :
    ∑ i, frobSq m (f i) ≤ L.prod * C := by
  calc
    _ ≤ ∑ _ : Index (shape L), C := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [value_dir] using hb _ (unit_dir i)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, shape_card, nsmul_eq_mul]

/-- No regularity or positivity assumption on the terminal format
is needed to pass from equality in the sum to equality in each slice. -/
theorem saturate (L : List ℕ) (f : Index (shape L) → Tensor n) {C : ℝ}
    (hb : ∀ x, unitInputs (shape L) x → frobSq n (value (shape L) f x) ≤ C)
    (he : ∑ i, frobSq n (f i) = L.prod * C)
    (x : Inputs (shape L)) (hx : unitInputs (shape L) x) :
    frobSq n (value (shape L) f x) = C := by
  induction L with
  | nil =>
    let i : Index (shape []) := fun j => Fin.elim0 j
    have hu (j : Index (shape [])) : j = i := funext fun v => Fin.elim0 v
    rw [Finset.sum_eq_single i] at he
    · rw [value_nil]
      simpa only [List.prod_nil, Nat.cast_one,one_mul] using he
    · intro j _ hj
      exact (hj (hu j)).elim
    · exact fun h => (h (Finset.mem_univ i)).elim
  | cons a L ih =>
    let m := shape L
    change Index (prepend a m) → Tensor n at f
    change Inputs (prepend a m) at x
    have hcap (u : V a) (hu : vecSq u = 1) (y : Inputs m) (hy : unitInputs m y) :
        frobSq n (∑ i, u i • value m (rows a m f i) y) ≤ C := by
      rw [← value_cons]
      exact hb _ ((unit_args a m u y).mpr ⟨hu,hy⟩)
    have hh (i : Fin a) (y : Inputs m) (hy : unitInputs m y) :
        frobSq n (value m (rows a m f i) y) ≤ C := by
      simpa [basis,Pi.single_apply,ite_smul] using hcap _ (vs_basis i) y hy
    have hsum : ∑ i, (∑ j, frobSq n (rows a m f i j)) = ∑ _ : Fin a, (L.prod : ℝ) * C := by
      have he' : ∑ i : Index (prepend a m), frobSq n (f i) = (a :: L).prod * C := he
      rw [← (idx a m).sum_comp, Fintype.sum_prod_type, List.prod_cons, Nat.cast_mul] at he'
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
      exact he'
    have heq := (Finset.sum_eq_sum_iff_of_le
      (fun i (_ : i ∈ Finset.univ) => sum_cap (L := L) (rows a m f i) (hh i))).mp hsum
    obtain ⟨⟨u,y⟩,rfl⟩ := (args a m).surjective x
    obtain ⟨hu,hy⟩ := (unit_args a m _ _).mp hx
    change frobSq n (value (prepend a m) f (args a m (u,y))) = C
    rw [value_cons]
    exact saturate_one (fun i => value m (rows a m f i) y)
      (fun w hw => hcap w hw y hy)
      (fun i => ih (rows a m f i) (hh i) (heq i (Finset.mem_univ _)) y hy) u hu

end Reduction

end TensorFrontiers.TR19
