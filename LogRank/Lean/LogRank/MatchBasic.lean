module

public import LogRank.MixingCriterion

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Match

open Equiv Finset Matrix

/-- A finite average with real output. -/
def av {ι : Type} [Fintype ι] (a : ι → ℝ) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ i, a i

theorem av_const {ι : Type} [Fintype ι] [Nonempty ι] (c : ℝ) :
    av (fun _ : ι => c) = c := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [av, hn]

theorem av_congr {ι : Type} [Fintype ι] {a b : ι → ℝ} (h : ∀ i, a i = b i) :
    av a = av b := congrArg av (funext h)

theorem av_equiv {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (a : κ → ℝ) :
    av (fun i => a (e i)) = av a := by
  rw [av, av, e.sum_comp, Fintype.card_congr e]

theorem av_comm {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → κ → ℝ) :
    av (fun i => av (a i)) = av (fun j => av (fun i => a i j)) := by
  simp only [av, ← mul_sum]
  rw [sum_comm]
  ring

theorem av_sum {ι κ : Type} [Fintype ι] (s : Finset κ) (a : ι → κ → ℝ) :
    av (fun i => ∑ j ∈ s, a i j) = ∑ j ∈ s, av (fun i => a i j) := by
  simp only [av, ← mul_sum]
  rw [sum_comm]

theorem av_smul {ι : Type} [Fintype ι] (a : ι → ℝ) (c : ℝ) :
    av (fun i => c * a i) = c * av a := by
  simp only [av, ← mul_sum]
  ring

theorem av_prod {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι × κ → ℝ) :
    av a = av (fun i => av (fun j => a (i,j))) := by
  simp only [av, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, ← mul_sum]
  rw [mul_inv]
  ring

/-- Squared Hilbert norm. -/
def mass {ι : Type} [Fintype ι] (A : ι → ℝ) : ℝ := A ⬝ᵥ A

theorem mass_nonneg {ι : Type} [Fintype ι] (A : ι → ℝ) : 0 ≤ mass A :=
  sum_nonneg fun i _ => mul_self_nonneg (A i)

/-- Pull back a word by averaging the permutations of its positions. -/
def shuffle {g : ℕ} {H : Type} (F : (Fin g → H) → ℝ) (x : Fin g → H) : ℝ :=
  av (fun σ : Perm (Fin g) => F (x ∘ σ))

variable {g : ℕ} {H L : Type}

theorem shuffle_inv (F : (Fin g → H) → ℝ) (x : Fin g → H) :
    shuffle F x = av (fun σ : Perm (Fin g) => F (x ∘ σ.symm)) := by
  exact (av_equiv (Equiv.inv (Perm (Fin g))) (fun σ => F (x ∘ σ))).symm

theorem shuffle_perm (F : (Fin g → H) → ℝ) (x : Fin g → H) (τ : Perm (Fin g)) :
    shuffle F (x ∘ τ) = shuffle F x :=
  av_equiv (Equiv.mulLeft τ) (fun σ => F (x ∘ σ))

theorem shuffle_input (F : (Fin g → H) → ℝ) (τ : Perm (Fin g)) :
    shuffle (fun x => F (x ∘ τ)) = shuffle F :=
  funext fun x => av_equiv (Equiv.mulRight τ) (fun σ => F (x ∘ σ))

theorem shuffle_invariant (F : (Fin g → H) → ℝ)
    (h : ∀ (x : Fin g → H) (σ : Perm (Fin g)), F (x ∘ σ) = F x) :
    shuffle F = F := by
  funext x
  exact (av_congr (fun σ => h x σ)).trans (av_const _)

theorem shuffle_pair [Fintype H] (F G : (Fin g → H) → ℝ) :
    shuffle F ⬝ᵥ G = F ⬝ᵥ shuffle G := by
  change (∑ x, av (fun σ : Perm (Fin g) => F (x ∘ σ)) * G x) =
    ∑ x, F x * av (fun σ : Perm (Fin g) => G (x ∘ σ))
  trans av (fun σ : Perm (Fin g) => ∑ x : Fin g → H, F (x ∘ σ) * G x)
  · rw [av_sum]
    simp only [av, mul_assoc, sum_mul]
  trans av (fun σ : Perm (Fin g) => ∑ x : Fin g → H, F x * G (x ∘ σ.symm))
  · apply av_congr
    intro σ
    refine Fintype.sum_equiv (σ.symm.arrowCongr (Equiv.refl H)) _ _ ?_
    intro x
    simp [Equiv.arrowCongr, Function.comp_def]
  · rw [av_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [av_smul]
    exact congrArg (F x * ·) (shuffle_inv G x).symm

/-- Independent row and column words. -/
abbrev Words (H L : Type) (g : ℕ) := (Fin g → H) × (Fin g → L)
abbrev Tensor (H L : Type) (g : ℕ) := Words H L g → ℝ

def sym (F : Tensor H L g) : Tensor H L g :=
  fun z => shuffle (fun x => shuffle (fun y => F (x,y)) z.2) z.1

theorem sym_apply (F : Tensor H L g) (x : Fin g → H) (y : Fin g → L) :
    sym F (x,y) =
      av (fun σ : Perm (Fin g) => av (fun τ : Perm (Fin g) => F (x ∘ σ,y ∘ τ))) := rfl

theorem sym_comm (F : Tensor H L g) (x : Fin g → H) (y : Fin g → L) :
    sym F (x,y) = shuffle (fun b => shuffle (fun a => F (a,b)) x) y :=
  av_comm (fun σ τ : Perm (Fin g) => F (x ∘ σ,y ∘ τ))

theorem sym_perm (F : Tensor H L g) (x : Fin g → H) (y : Fin g → L)
    (σ τ : Perm (Fin g)) : sym F (x ∘ σ, y ∘ τ) = sym F (x,y) := by
  unfold sym
  dsimp only
  rw [shuffle_perm]
  simp only [shuffle_perm]

theorem sym_input (F : Tensor H L g) (σ τ : Perm (Fin g)) :
    sym (fun z => F (z.1 ∘ σ,z.2 ∘ τ)) = sym F := by
  funext ⟨x,y⟩
  rw [sym_apply, sym_apply]
  refine (av_congr fun π => ?_).trans
    (av_equiv (Equiv.mulRight σ) (fun γ => av (fun δ : Perm (Fin g) => F (x ∘ γ,y ∘ δ))))
  exact av_equiv (Equiv.mulRight τ) (fun δ => F (x ∘ π ∘ σ,y ∘ δ))

theorem sym_idem (F : Tensor H L g) : sym (sym F) = sym F := by
  funext ⟨x,y⟩
  rw [sym_apply]
  simp only [sym_perm, av_const]

theorem sym_pair [Fintype H] [Fintype L] (F G : Tensor H L g) :
    sym F ⬝ᵥ G = F ⬝ᵥ sym G := by
  change (∑ z : Words H L g, sym F z * G z) = ∑ z : Words H L g, F z * sym G z
  rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type]
  trans ∑ y : Fin g → L, ∑ x : Fin g → H,
    shuffle (fun b => F (x,b)) y * shuffle (fun a => G (a,y)) x
  · exact sum_congr rfl (fun y _ => shuffle_pair (fun a => shuffle (fun b => F (a,b)) y)
      (fun a => G (a,y)))
  · rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    simp_rw [sym_comm]
    exact shuffle_pair (fun b => F (x,b)) (fun b => shuffle (fun a => G (a,b)) x)

theorem mass_sym [Fintype H] [Fintype L] (F : Tensor H L g) :
    mass (sym F) = F ⬝ᵥ sym F := by
  rw [mass, sym_pair, sym_idem]

def pure (v : H → ℝ) (w : L → ℝ) (g : ℕ) : Tensor H L g :=
  fun z => ∏ i, v (z.1 i) * w (z.2 i)

theorem sym_pure (v : H → ℝ) (w : L → ℝ) :
    sym (pure v w g) = pure v w g := by
  funext ⟨x,y⟩
  rw [sym_apply]
  simp only [pure, prod_mul_distrib, Function.comp_apply]
  refine (av_congr fun σ => ?_).trans (av_const _)
  refine (av_congr fun τ => ?_).trans (av_const _)
  exact congrArg₂ (· * ·) (Equiv.prod_comp σ (fun i => v (x i))) (Equiv.prod_comp τ (fun i => w (y i)))

end LogRank.Match
