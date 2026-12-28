module

public import LogRank.NilWords

/-! The recursion uses only words through the degree of the polynomial. The constant coefficient stays zero. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.NilTest

open Finset
open scoped Classical
variable {Z : Type} {d k s j : ℕ}

open Jet Matrix MvPolynomial
variable [Fintype Z]

def Realized (d k : ℕ) (P : MvPolynomial Z ℝ) : Prop :=
  ∃ f : Key Z d → ℝ, DegreeLE f k ∧ f (empty Z d) = 0 ∧ ordinary f = P

variable {P Q : MvPolynomial Z ℝ}

theorem realize_X (hd : 1 ≤ d) (i : Z) : Realized d 1 (X i) := by
  let a : Key Z d := ⟨[i],hd⟩
  have hn : empty Z d ≠ a := by
    intro h
    have he : ([] : List Z) = [i] := congrArg Subtype.val h
    cases he
  refine ⟨Pi.single a 1,?_,Pi.single_eq_of_ne hn _,?_⟩
  · intro c hc
    apply Pi.single_eq_of_ne
    intro h
    rw [h] at hc
    exact (lt_irrefl 1) hc
  apply MvPolynomial.funext
  intro x
  rw [ordinary_eval,eval_X,dotProduct_single,mul_one]
  simp [Jet.eval,a]

theorem Realized.add (hP : Realized d k P) (hQ : Realized d k Q) :
    Realized d k (P+Q) := by
  obtain ⟨f,hf,he,rfl⟩ := hP
  obtain ⟨g,hg,he',rfl⟩ := hQ
  refine ⟨f+g,?_,by rw [Pi.add_apply,he,he',add_zero],?_⟩
  · intro a ha
    rw [Pi.add_apply,hf a ha,hg a ha,add_zero]
  apply MvPolynomial.funext
  intro x
  rw [map_add,ordinary_eval,ordinary_eval,ordinary_eval,dotProduct_add]

theorem Realized.scale (hP : Realized d k P) (c : ℝ) : Realized d k (C c * P) := by
  obtain ⟨f,hf,he,rfl⟩ := hP
  refine ⟨c • f,?_,by rw [Pi.smul_apply,he,smul_zero],ordinary_smul c f⟩
  intro a ha
  rw [Pi.smul_apply,hf a ha,smul_zero]

theorem Realized.mul (hP : Realized d k P) (hQ : Realized d k Q)
    (hd : k+k ≤ d) : Realized d (k+k) (P*Q) := by
  obtain ⟨f,hf,he,rfl⟩ := hP
  obtain ⟨g,hg,_,rfl⟩ := hQ
  exact ⟨concat f g,hf.concat hg,by rw [Square.concat_nil,he,zero_mul],
    ordinary_product hf hg hd⟩

theorem Realized.join (hP : Realized d k P) (hQ : Realized d k Q)
    (t : ℝ) (hd : k+k ≤ d) : Realized d (k+k) (joinPair C t P Q) :=
  (((hQ.scale (-t)).add hP).mul (hP.add hQ) hd).scale _

end LogRank.NilTest
