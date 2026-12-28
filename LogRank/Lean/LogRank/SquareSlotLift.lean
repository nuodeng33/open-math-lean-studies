module

public import LogRank.SquareSlotScale

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square

open Equiv Finset Matrix
open Jet Compression

open scoped Classical

variable {X Z : Type} [Fintype Z] {d D : ℕ} {r : Z → ℝ}

def prolong (f : Key Z d → ℝ) (a : Key Z D) :=
  if h : a.val.length ≤ d then f ⟨a.val,h⟩ else 0

theorem pairing_lift (h : d ≤ D) (f : Key Z d → ℝ) (r : Z → ℝ) (v : Key Z D → ℝ) :
    attenuate r (prolong f) ⬝ᵥ v = f ⬝ᵥ truncate h (attenuate r v) := by
  symm
  rw [dotProduct,dotProduct]
  apply Fintype.sum_of_injective (embed Z h) (embed Z h).injective
  · intro a ha
    have hh : ¬a.val.length ≤ d := fun ht => ha ⟨⟨a.val,ht⟩,rfl⟩
    simp [attenuate,prolong,hh]
  intro a
  have he : (prolong f) (embed Z h a) = f a := by
    rw [prolong,dite_eq_left (show (embed Z h a).val.length ≤ d from a.property)]
    rfl
  rw [truncate,attenuate,attenuate,he]
  ring

def refit (z : X → Z → ℝ) (x : X) (r : Z → ℝ) (f : Key Z d → ℝ) : Key Z D → ℝ :=
  E (inflate r z) x *ᵥ attenuate r (prolong f)

theorem refit_mem (z : X → Z → ℝ) (x : X) (r : Z → ℝ) (f : Key Z d → ℝ) :
    refit (D := D) z x r f ∈ space (inflate r z) x :=
  E_mem _ _ _

theorem refit_pair (h : d ≤ D) (z : X → Z → ℝ) (x : X) (r : Z → ℝ)
    (f : Key Z d → ℝ) {v : Key Z D → ℝ} (hv : v ∈ space (inflate r z) x) :
    refit z x r f ⬝ᵥ v = f ⬝ᵥ truncate h (attenuate r v) := by
  rw [refit,dotProduct_comm,adjoint,E_symm,E_fix _ _ hv,dotProduct_comm,pairing_lift h]

theorem refit_eval (h : d ≤ D) (z : X → Z → ℝ) (x i : X) (hr : ∀ a, 1 ≤ r a)
    (f : Key Z d → ℝ) :
    Jet.eval (d := D) (inflate r z i-inflate r z x) ⬝ᵥ refit z x r f =
      Jet.eval (z i-z x) ⬝ᵥ f := by
  rw [dotProduct_comm,refit_pair h _ _ _ _ (eval_mem _ _ i),attenuate_eval hr,
    dotProduct_comm]
  rfl

theorem refit_empty (h : d ≤ D) (z : X → Z → ℝ) (x : X) (hr : ∀ a, 1 ≤ r a)
    (f : Key Z d → ℝ) : refit z x r f (empty Z D) = f (empty Z d) := by
  have hq := refit_eval h z x x hr f
  rwa [sub_self,sub_self,eval_zero,eval_zero,one_dot,one_dot] at hq

theorem en_pairing_bound {I : Type} [Fintype I] (S : Submodule ℝ (I → ℝ)) {g : I → ℝ}
    (hg : g ∈ S) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ v ∈ S, en v ≤ 1 → |g ⬝ᵥ v|^4 ≤ C) :
    en g ^ 2 ≤ C := by
  rcases (en_nn g).eq_or_lt with he|he
  · rw [← he,zero_pow (by decide : 2 ≠ 0)]
    exact hc
  let a := Real.sqrt (en g)
  have ha : 0 < a := Real.sqrt_pos.mpr he
  have hsq : a ^ 2 = en g := Real.sq_sqrt he.le
  have hh : en (a⁻¹ • g) ≤ 1 := by
    rw [en_factor,← hsq,inv_pow,inv_mul_cancel₀ (sq_pos_of_pos ha).ne']
  have hd := h _ (S.smul_mem a⁻¹ hg) hh
  have hp : g ⬝ᵥ a⁻¹ • g = a := by
    rw [dotProduct_smul,smul_eq_mul,← en,← hsq,sq,inv_mul_cancel_left₀ ha.ne']
  rw [hp,abs_of_pos ha,show (4:ℕ) = 2*2 by decide,pow_mul,hsq] at hd
  exact hd

end LogRank.Square
