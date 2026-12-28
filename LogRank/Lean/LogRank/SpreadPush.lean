module

public import LogRank.SpreadLaw

/-! Expectation rules for images and mixtures. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Spread

open Finset Real
open scoped Classical
variable {A B C D I G : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype I] [Fintype G]


theorem law_ext {p q : Law A} (h : ∀ f, E p f = E q f) : p = q := by
  apply Subtype.ext
  funext a
  simpa [E] using h (fun x => if x = a then 1 else 0)

def law (p : Law A) (F : A → B) : Law B :=
  ⟨fun b => ∑ a, if F a = b then p.val a else 0,by
    constructor
    · exact fun b => sum_nonneg fun a _ => ite_nonneg (nn p a) le_rfl
    · rw [sum_comm]
      simpa using total p⟩

theorem E_law (p : Law A) (F : A → B) (f : B → ℝ) :
    E (law p F) f = E p (fun a => f (F a)) := by
  simp only [E,law,Finset.sum_mul]
  rw [sum_comm]
  simp [ite_mul]

theorem law_pos (p : Law A) (F : A → B) {a : A} (ha : 0 < p.val a) :
    0 < (law p F).val (F a) := by
  unfold law
  exact sum_pos' (fun b _ => ite_nonneg (nn p b) le_rfl)
    ⟨a,mem_univ _,by simp [ha]⟩

theorem law_comp (p : Law A) (F : A → B) (J : B → C) :
    law (law p F) J = law p (fun a => J (F a)) := by
  apply law_ext
  intro f
  rw [E_law,E_law,E_law]

@[simp] theorem law_id (p : Law A) : law p (fun a => a) = p :=
  law_ext (fun f => E_law _ _ f)

def mix (p : Law A) (q : A → Law B) : Law B :=
  ⟨fun b => E p (fun a => (q a).val b),by
    constructor
    · exact fun b => sum_nonneg fun a _ => mul_nonneg (nn p a) (nn (q a) b)
    · simp only [E]
      rw [sum_comm]
      simp only [← Finset.mul_sum,total,mul_one]⟩

theorem E_mix (p : Law A) (q : A → Law B) (f : B → ℝ) :
    E (mix p q) f = E p (fun a => E (q a) f) := by
  simp only [E,mix,Finset.sum_mul,Finset.mul_sum]
  rw [sum_comm]
  simp only [mul_assoc]

theorem mix_pos (p : Law A) (q : A → Law B) {a : A} {b : B}
    (ha : 0 < p.val a) (hb : 0 < (q a).val b) : 0 < (mix p q).val b :=
  sum_pos' (fun i _ => mul_nonneg (nn p i) (nn (q i) b)) ⟨a,mem_univ _,mul_pos ha hb⟩

theorem law_mix (p : Law A) (q : A → Law B) (F : B → C) :
    law (mix p q) F = mix p (fun a => law (q a) F) := by
  apply law_ext
  intro f
  simp only [E_law,E_mix]

theorem law_inj {F : A → B} (hf : Function.Injective F) (p : Law A) (a : A) :
    (law p F).val (F a) = p.val a := by simp [law,hf.eq_iff]

end LogRank.Spread
