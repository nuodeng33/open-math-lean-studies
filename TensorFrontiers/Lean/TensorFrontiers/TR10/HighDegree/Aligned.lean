module

public import TensorFrontiers.TR10.HighDegree.System

/-! Symmetry identifies the row actions of jointly removable slots. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Set Filter Topology Matrix Module
open scoped Classical

namespace TensorFrontiers.TR10.HighDegree

variable {d n r : ℕ}

def dot (v : Space r) : Space r →ₗ[ℂ] ℂ where
  toFun w := v ⬝ᵥ w
  map_add' _ _ := dotProduct_add _ _ _
  map_smul' _ _ := dotProduct_smul _ _ _

theorem full_rows {m : Family d n r} {x : Config d n} {I : Finset (Fin d)}
    (h : image m x I = ⊤) (l k : Space r)
    (he : ∀ y, Varies x y I → l ⬝ᵥ m y = k ⬝ᵥ m y) : l = k := by
  have hk : LinearMap.ker (dot l - dot k) = ⊤ :=
    image_induction h fun y hy => sub_eq_zero.mpr (he y hy)
  funext i
  have hv : Pi.single i (1 : ℂ) ∈ LinearMap.ker (dot l - dot k) := by rw [hk]; trivial
  change l ⬝ᵥ Pi.single i 1 - k ⬝ᵥ Pi.single i 1 = 0 at hv
  rwa [dotProduct_single_one, dotProduct_single_one, sub_eq_zero] at hv

variable {T : Tensor d n} {F : Frame T r} {x : Config d n}
  {i j k : Fin d} {I : Finset (Fin d)}

theorem frame_full (h : Large F.m x I) : image F.m x I = ⊤ :=
  h.spans (packet_cont F.E) F.full

theorem available_of_large (h : Large F.m x I) (hi : i ∉ I) : Available F i :=
  ⟨_, spanning_of_image hi (frame_full h)⟩

namespace System

variable (S : System F)

/-- A usable slot can be normalized while preserving the full frozen image. -/
theorem full_changed (h : image F.m x I = ⊤) (hi : i ∉ I) :
    image F.m (Function.update x i S.c) I = ⊤ := by
  let P := image F.m (Function.update x i S.c) I
  let L := (S.R i (x i)).mulVecLin
  have ha : Available F i := ⟨_, spanning_of_image hi h⟩
  have he : P.map L = ⊤ := by
    apply image_induction h
    intro y hy
    have hz : Varies (Function.update x i S.c) (Function.update y i S.c) I := by
      intro j hj
      by_cases e : j = i
      · simp [e]
      rw [Function.update_of_ne e, Function.update_of_ne e, hy j hj]
    refine ⟨F.m (Function.update y i S.c), image_mem hz, ?_⟩
    change S.R i (x i) *ᵥ _ = F.m y
    rw [← hy i hi]
    exact (S.R_word ha y).symm
  have hr := Submodule.finrank_map_le L P
  rw [he] at hr
  exact Submodule.eq_of_le_of_finrank_le le_top hr

def Aligned (i j : Fin d) : Prop :=
  Available F i ∧ Available F j ∧
    ∀ u, F.l ᵥ* S.R i u = F.l ᵥ* S.R j u

theorem aligned_refl (h : Available F i) : S.Aligned i i := ⟨h, h, fun _ => rfl⟩

theorem aligned_trans (hij : S.Aligned i j) (hjk : S.Aligned j k) : S.Aligned i k :=
  ⟨hij.1, hjk.2.1, fun u => (hij.2.2 u).trans (hjk.2.2 u)⟩

theorem aligned_of_large (hs : Symmetric T) (h : Large F.m x I)
    (hi : i ∉ I) (hj : j ∉ I) : S.Aligned i j := by
  have ha := available_of_large h hi
  have hb := available_of_large h hj
  by_cases hij : i = j
  · subst j
    exact S.aligned_refl ha
  refine ⟨ha, hb, fun u => ?_⟩
  have he := S.full_changed (S.full_changed (frame_full h) hi) hj
  apply full_rows he
  intro y hy
  have hyi : y i = S.c := by
    rw [hy i hi, Function.update_of_ne hij, Function.update_self]
  have hyj : y j = S.c := by rw [hy j hj, Function.update_self]
  have hstep (l : Fin d) (hl : Available F l) (hyl : y l = S.c) :
      (F.l ᵥ* S.R l u) ⬝ᵥ F.m y = ev T (Function.update y l u) := by
    rw [← F.eval, S.R_step hl, ← hyl, Function.update_eq_self, dotProduct_mulVec]
  have hswap : (Function.update y i u) ∘ Equiv.swap i j = Function.update y j u := by
    funext t
    rw [Function.comp_apply]
    by_cases hti : t = i
    · subst t
      simp [hij, Ne.symm hij, hyi, hyj]
    by_cases htj : t = j
    · subst t
      simp
    rw [Equiv.swap_apply_of_ne_of_ne hti htj, Function.update_of_ne hti, Function.update_of_ne htj]
  rw [hstep i ha hyi, hstep j hb hyj, ← hswap, ev_symmetric hs]

theorem pow_transfer (h : S.Aligned i j) (u : Space n) (k : ℕ) :
    F.l ᵥ* (S.R i u)^k = F.l ᵥ* (S.R j u)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← vecMul_vecMul, ih, vecMul_vecMul,
      ((S.R_comm j i u u).pow_left k).eq, ← vecMul_vecMul, h.2.2 u,
      vecMul_vecMul, ← pow_succ']

end System

end TensorFrontiers.TR10.HighDegree
