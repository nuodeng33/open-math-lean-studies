module

public import TensorFrontiers.TR10.Stability.Basic
public import TensorFrontiers.TR10.Cubic.Upper.Arc

/-! Cubic degenerations indexed by any finite set. Adjoining a unit cube requires only one extra term. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped Classical

namespace TensorFrontiers.TR10.Stability

open Cubic

variable {ι κ : Type}

def OrdinaryLimit (T : Cube ι) (κ : Type) [Fintype κ] : Prop :=
  ∃ (x y z : ℕ → κ → ι → ℂ),
    Tendsto (fun s => tri 1 (x s) (y s) (z s)) atTop (𝓝 T)

variable [Fintype κ] {T : Cube ι} {m : ℕ}

theorem ordinary_iff (e : Fin m ≃ ι) :
    Border (encode e T) (Fintype.card κ) ↔ OrdinaryLimit T κ := by
  rw [border_iff]
  let z := Fintype.equivFin κ
  constructor
  · rintro ⟨u,h⟩
    let col (i : Fin 3) (s : ℕ) (t : κ) (j : ι) := u s (z t) i (e.symm j)
    refine ⟨col 0,col 1,col 2,?_⟩
    have hh := ((Normalize.decode_cont e).tendsto _).comp h
    rw [Normalize.encode_decode] at hh
    apply hh.congr'
    apply Eventually.of_forall
    intro s
    funext i j k
    change Normalize.decode e (cp (u s)) i j k = _
    unfold Normalize.decode cp
    rw [← Equiv.sum_comp z]
    simp [col,tri,Fin.prod_univ_three]
  rintro ⟨x,y,w,h⟩
  let a (s : ℕ) (t : κ) : Fin 3 → Fin m → ℂ :=
    ![fun i => x s t (e i),fun i => y s t (e i),fun i => w s t (e i)]
  refine ⟨fun s b => a s (z.symm b),?_⟩
  have hc : Continuous (encode e) := by unfold encode; fun_prop
  apply ((hc.tendsto _).comp h).congr'
  apply Eventually.of_forall
  intro s
  funext v
  change encode e (tri 1 (x s) (y s) (w s)) v = ∑ j, ∏ i, a s (z.symm j) i (v i)
  rw [z.symm.sum_comp (fun u => ∏ i, a s u i (v i))]
  simp [a,encode,tri,Fin.prod_univ_three]

theorem ordinary_add (h : OrdinaryLimit T κ) :
    OrdinaryLimit (addOne T) (κ ⊕ Unit) := by
  obtain ⟨x,y,z,h⟩ := h
  refine ⟨fun s => extendPoints (x s),fun s => extendPoints (y s),
    fun s => extendPoints (z s),?_⟩
  have hc : Continuous (addOne (ι := ι)) := by
    refine continuous_pi fun i => continuous_pi fun j => continuous_pi fun k => ?_
    cases i <;> cases j <;> cases k <;> simp only [addOne] <;> fun_prop
  apply ((hc.tendsto _).comp h).congr'
  apply Eventually.of_forall
  intro s
  funext i j k
  cases i <;> cases j <;> cases k <;>
    simp [addOne,tri,Fintype.sum_sum_type,extendPoints]

def Permutes (T : Cube ι) : Prop :=
  (∀ i j k, T i j k = T j i k) ∧ ∀ i j k, T i j k = T i k j

theorem permutes_add (h : Permutes T) : Permutes (addOne T) := by
  constructor <;> intro i j k <;> cases i <;> cases j <;> cases k <;>
    first | rfl | exact h.1 _ _ _ | exact h.2 _ _ _

theorem permutes_of (e : Fin m ≃ ι) (h : Symmetric (encode e T)) : Permutes T := by
  constructor <;> intro i j k
  · have hh := h (Equiv.swap 0 1) ![e.symm i,e.symm j,e.symm k]
    simpa [encode,show Equiv.swap (0 : Fin 3) 1 2 = 2 by decide] using hh.symm
  have hh := h (Equiv.swap 1 2) ![e.symm i,e.symm j,e.symm k]
  simpa [encode,show Equiv.swap (1 : Fin 3) 2 0 = 0 by decide] using hh.symm

def OverQ (T : Cube ι) : Prop := ∀ i j k, ∃ z : ℚ, (z : ℂ) = T i j k

theorem rational_add (h : OverQ T) : OverQ (addOne T) := by
  intro i j k
  cases i <;> cases j <;> cases k <;> simp only [addOne] <;>
    first | exact h _ _ _ | exact ⟨0,Rat.cast_zero⟩ | exact ⟨1,Rat.cast_one⟩

end TensorFrontiers.TR10.Stability
