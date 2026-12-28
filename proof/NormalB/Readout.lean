module

public import NormalB.Final

/-! The last readout is free, including its constant. Translation and output scaling are reversible. -/
@[expose] public section
namespace MultiplicationBudget.NormalB
open Polynomial OrderedB
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 1800000

variable {K : Type} [Field K]

structure Data (K : Type) where
  chain : Final K
  offset : K
  weights : Seven K

namespace Data

def value (p : Data K) := C p.offset + p.chain.frame p.weights

lemma atZero (p : Data K) : eval 0 p.value = p.offset := by
  rw [value,eval_add,eval_C,p.chain.basis.origin,add_zero]

lemma bound (p : Data K) : p.value.natDegree ≤ 32 :=
  (natDegree_add_le ..).trans (max_le (by simp) (p.chain.basis.bound p.weights))

structure Move (h : K) (p q : Data K) : Prop where
  chain : Final.Move h p.chain q.chain
  output : taylor h p.value = q.value

variable {h : K} {x y z : Data K}

lemma Move.unique (m : Move h x y) (n : Move h x z) : y = z := by
  have eq := m.output.symm.trans n.output
  have ec := m.chain.unique n.chain
  have ek := congrArg (eval 0) eq
  rw [atZero,atZero] at ek
  rw [value,value,ec,ek] at eq
  have ew := z.chain.basis.injective (add_left_cancel eq)
  cases y; cases z
  exact (Data.mk.injEq ..).mpr ⟨ec,ek,ew⟩

lemma Move.back (m : Move h x y) : Move (-h) y x := by
  refine ⟨m.chain.back,?_⟩
  rw [←m.output,taylor_taylor,neg_add_cancel,taylor_zero]

theorem moves (h : K) (x : Data K) : ∃ y, Move h x y := by
  obtain ⟨f,hf⟩ := Final.moves h x.chain
  obtain ⟨w,hw⟩ := hf.carries x.weights
  refine ⟨⟨f,x.offset+eval h (x.chain.frame x.weights),w⟩,hf,?_⟩
  change taylor h (C x.offset+x.chain.frame x.weights) = C _ + f.frame w
  rw [map_add,taylor_C,hw,shift,map_add]
  ring

def slide (h : K) (x : Data K) := (moves h x).choose

lemma moved (h : K) (x : Data K) : Move h x (slide h x) := (moves h x).choose_spec

def translate (h : K) : Data K ≃ Data K where
  toFun := slide h
  invFun := slide (-h)
  left_inv x := (moved _ _).unique (moved h x).back
  right_inv x := (moved _ _).unique (show Move h (slide (-h) x) x from
    by simpa only [neg_neg] using (moved (-h) x).back)

lemma translated_value (h : K) (x : Data K) : (translate h x).value = taylor h x.value :=
  (moved h x).output.symm

def rescale (c : K) (x : Data K) : Data K :=
  ⟨x.chain,c*x.offset,c • x.weights⟩

lemma scaled_value (c : K) (x : Data K) : (rescale c x).value = c • x.value := by
  change C (c*x.offset)+x.chain.frame (c • x.weights) = c • (C x.offset+x.chain.frame x.weights)
  rw [map_mul,map_smul,smul_add,←smul_eq_C_mul]

def scaling (c : K) (hc : c ≠ 0) : Data K ≃ Data K where
  toFun := rescale c
  invFun := rescale c⁻¹
  left_inv x := by
    simp only [rescale,inv_mul_cancel_left₀ hc,inv_smul_smul₀ hc]
  right_inv x := by
    simp only [rescale,mul_inv_cancel_left₀ hc,smul_inv_smul₀ hc]

end Data

end
end MultiplicationBudget.NormalB
