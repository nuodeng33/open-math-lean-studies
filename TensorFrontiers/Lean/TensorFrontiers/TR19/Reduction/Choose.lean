module

public import TensorFrontiers.TR19.Reduction.Values
public import TensorFrontiers.TR19.Reduction.Cross

/-! A simultaneous multilinear choice of the full direction for an arbitrary prefix. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace TensorFrontiers.TR19

open Pencil Square Hurwitz
open scoped Matrix

variable {a k p q d : ℕ}

namespace Reduction

open Extension

theorem shape_pos {L : List ℕ} (hL : ∀ i ∈ L, 0 < i) :
    ∀ j, 0 < shape L j :=
  prependMany_pos ![] (fun i => Fin.elim0 i) L hL

theorem lifted (L : List ℕ) (hL : ∀ i ∈ L, 0 < i)
    (hk : 0 < k) (hp : Odd p) {A : Index (shape L) → Family k p}
    (ha : ∀ x, unitInputs (shape L) x → Tight (value (shape L) A x)) :
    ∃ f : Index (shape L) → V k, ∀ x, unitInputs (shape L) x →
      vecSq (value (shape L) f x) = 1 ∧
      ∀ v, gain 1 (value (shape L) A x) v = (value (shape L) f x ⬝ᵥ v)^2 := by
  induction L with
  | nil =>
    obtain ⟨x,hx⟩ := unitInputs_nonempty (shape []) (shape_pos hL)
    have hb := ha x hx
    rw [value_nil] at hb
    obtain ⟨z,hz,hs⟩ := hb.axis hk hp
    refine ⟨fun _ => z, fun y _ => ?_⟩
    rw [value_nil, value_nil]
    exact ⟨hz,hs⟩
  | cons a L ih =>
    obtain ⟨ha',hL⟩ := List.forall_mem_cons.mp hL
    let n := shape L
    change Index (prepend a n) → Family k p at A
    let M (x : Inputs n) (i : Fin a) := value n (rows a n A i) x
    have hb (x : Inputs n) (hx : unitInputs n x) (u : V a) (hu : vecSq u = 1) :
        Tight (∑ i, u i • M x i) := by
      rw [show (∑ i, u i • M x i) = value (prepend a n) A (args a n (u,x)) from
        (value_cons A u x).symm]
      exact ha _ ((unit_args a n u x).mpr ⟨hu,hx⟩)
    have hunit (u : V a) (hu : vecSq u = 1) :
        ∃ f : Index n → V k, ∀ x, unitInputs n x →
          root (score (M x)) u (value n f x) := by
      have ht (x : Inputs n) (hx : unitInputs n x) :
          Tight (value n (restrict a n A u) x) := by
        rw [value_restrict, value_cons]
        exact hb x hx u hu
      obtain ⟨f,hf⟩ := ih hL ht
      refine ⟨f, fun x hx => ⟨(hf x hx).1.trans hu.symm, fun v => ?_⟩⟩
      have h := (hf x hx).2 v
      rw [value_restrict, value_cons] at h
      rw [score, hu]
      exact h
    have hone : (1 : V a) ≠ 0 := by
      intro H
      have e := congrFun H ⟨0,ha'⟩
      exact one_ne_zero (show (1:ℝ)=0 from e)
    obtain ⟨r,u,_,hu,he⟩ := unit_scale _ hone
    obtain ⟨g,hg⟩ := hunit u hu
    let w := r • g
    have hw (x : Inputs n) (hx : unitInputs n x) :
        root (score (M x)) (1 : V a) (value n w x) := by
      rw [he, show value n w x = r • value n g x from value_smul _ _ _]
      exact root_mul (score_quad _) (hg _ hx) r
    choose f hf using fun i : Fin a => hunit (basis i) (vs_basis i)
    obtain ⟨x₀,hx₀⟩ := unitInputs_nonempty n (shape_pos hL)
    let sign (i : Fin a) := value n w x₀ ⬝ᵥ value n (f i) x₀
    have hs (i : Fin a) (x : Inputs n) (hx : unitInputs n x) :
        (value n w x ⬝ᵥ value n (f i) x)^2 = 1 := by
      rw [← (hw x hx).2, transition hk hp (hb x hx) _ _ (hf i x hx), basis_dot]
      simp
    let G (i : Fin a) := sign i • f i
    have hr (x : Inputs n) (hx : unitInputs n x) (i : Fin a) :
        root (score (M x)) (basis i) (value n (G i) x) := by
      unfold G
      rw [value_smul]
      exact (hf i x hx).scaleSign (hs i x₀ hx₀)
    have hsign (x : Inputs n) (hx : unitInputs n x) (i : Fin a) :
        value n w x ⬝ᵥ value n (G i) x = 1 := by
      have hh : value n w x ⬝ᵥ value n (f i) x = sign i :=
        constant_dot L w (f i) (hs i) x x₀ hx hx₀
      unfold G
      rw [value_smul (f i) x (sign i),dotProduct_smul,smul_eq_mul,hh,← pow_two]
      exact hs i x₀ hx₀
    refine ⟨mount a n G, fun y hy => ?_⟩
    obtain ⟨⟨v,x⟩,rfl⟩ := (args a n).surjective y
    obtain ⟨hv,hx⟩ := (unit_args a n _ _).mp hy
    have ht := (transition hk hp (hb x hx)).lift (roots hk hp (hb x hx))
      (score_quad (M x)) (hr x hx) (hw x hx) (hsign x hx) v
    change vecSq (value (prepend a n) (mount a n G) (args a n (v,x))) = 1 ∧
      ∀ z, gain 1 (value (prepend a n) A (args a n (v,x))) z =
        (value (prepend a n) (mount a n G) (args a n (v,x)) ⬝ᵥ z)^2
    simp only [value_cons, rows_mount]
    simp only [root,score,hv] at ht
    exact ht

end Reduction

end TensorFrontiers.TR19
