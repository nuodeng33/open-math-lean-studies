module

public import LogRank.BraidRead

/-! Any test that misses sufficiently few columns extends to the
whole product of words and columns. The misses must then disappear. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Braid

open Finset Real
open scoped Classical
open Matrix Module LogRankConjecture Greedy Echo
variable {X Y Z I E : Type} {f : X → Y → Bool} {a b d h k m n r s t u : ℕ}
variable {W : Submodule ℝ (Y → ℝ)} {v w : Y → ℝ} {A B : Finset Y}

def Bit (z : ℝ) := z = 0 ∨ z = 1

variable [Fintype Y] {l : Fin t → X} {p : (Fin t → Bool) → Y → ℝ}

def misses (z : Y → ℝ) := univ.filter fun y => ¬Bit (z y)

theorem binary (hl : Preserves f W l) (h₁ : 1 ∈ W) (hp : ∀ b, p b ∈ W)
    (h : charge (bitMatrix f).rank t*(misses (readWord f l p)).card < Fintype.card Y) :
    ∀ b y, Bit (p b y) := by
  let q := fun b => p b-1
  have he : locus (readWord f l p*readWord f l q) = misses (readWord f l p) := by
    ext y
    simp [locus,misses,Bit,readWord,q,sub_eq_zero]
  have hx : ∀ b, p b*q b = 0 :=
    transfer hl hp (fun b => W.sub_mem (hp b) h₁) (by rwa [he])
  intro b y
  have hzero : p b y*(p b y-1) = 0 := congrFun (hx b) y
  simpa [Bit,sub_eq_zero] using hzero

omit [Fintype Y] in
theorem dichotomy {c : (Fin t → Bool) → ℝ} {v : Y → ℝ}
    (h : ∀ b y, Bit (v y + c b)) :
    (∀ b b', c b = c b') ∨ ∀ y y', v y = v y' := by
  by_cases hc : ∀ b b', c b = c b'
  · exact .inl hc
  push Not at hc
  obtain ⟨b,b',hb⟩ := hc
  refine .inr fun y y' => ?_
  have ht := h b y
  have hu := h b' y
  have hm := h b y'
  have hn := h b' y'
  unfold Bit at ht hu hm hn
  grind

theorem additive (hl : Preserves f W l) (h₁ : 1 ∈ W) (hv : v ∈ W)
    (c : (Fin t → Bool) → ℝ)
    (h : charge (bitMatrix f).rank t*(misses (fun y => v y + c (reply f l y))).card <
      Fintype.card Y) :
    (∀ b y, Bit (v y+c b)) ∧ ((∀ b b', c b = c b') ∨ ∀ y y', v y = v y') := by
  have hc : ∀ b, (fun _ : Y => c b) ∈ W := by
    intro b
    convert W.smul_mem (c b) h₁ using 1
    ext y
    simp
  have he := binary hl h₁ (p:=fun b => v + fun _ => c b)
    (fun b => W.add_mem hv (hc b)) h
  exact ⟨he,dichotomy he⟩

end LogRank.Braid
