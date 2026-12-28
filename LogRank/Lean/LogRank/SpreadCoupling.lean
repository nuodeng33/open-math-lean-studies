module

public import LogRank.SpreadPush

/-! A finite conditional draw and the entropy chain rule. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Spread

open Finset Real
open scoped Classical
variable {A B C D I G : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype I] [Fintype G]


def draw (p : Law A) (q : A → Law B) : Law (A × B) :=
  ⟨fun z => p.val z.1 * (q z.1).val z.2,fun _ => mul_nonneg (nn _ _) (nn _ _),by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum,total,mul_one]⟩

def pair (p : Law A) (q : Law B) := draw p (fun _ => q)

theorem E_draw (p : Law A) (q : A → Law B) (F : A × B → ℝ) :
    E (draw p q) F = E p (fun a => E (q a) (fun b => F (a,b))) := by
  simp only [E,draw,Fintype.sum_prod_type,mul_assoc,Finset.mul_sum]

theorem E_pair (p : Law A) (q : Law B) (F : A × B → ℝ) :
    E (pair p q) F = E p (fun a => E q (fun b => F (a,b))) := E_draw _ _ _

theorem law_draw (p : Law A) (q : A → Law B) (F : A × B → C) :
    law (draw p q) F = mix p (fun a => law (q a) (fun b => F (a,b))) := by
  apply law_ext
  intro f
  simp only [E_law,E_mix,E_draw]

theorem law_pair (p : Law A) (q : Law B) (f : A → C) (g : B → D) :
    law (pair p q) (fun z => (f z.1,g z.2)) = pair (law p f) (law q g) := by
  apply law_ext
  intro w
  simp only [E_law,E_pair]

theorem law_fst (p : Law A) (q : A → Law B) : law (draw p q) Prod.fst = p := by
  apply law_ext
  intro f
  simp only [E_law,E_draw,E_const]

theorem law_snd (p : Law A) (q : A → Law B) : law (draw p q) Prod.snd = mix p q := by
  apply law_ext
  intro f
  simp only [E_law,E_draw,E_mix]

def H (p : Law A) := Moment.entropy p.val

theorem H_eq (p : Law A) : H p = E p (fun a => -log (p.val a)) := by
  simp [H,Moment.entropy,E,sum_neg_distrib]

theorem H_inj (p : Law A) {f : A → B} (hf : Function.Injective f) :
    H (law p f) = H p := by
  simp only [H_eq,E_law,law_inj hf]

theorem H_draw (p : Law A) (q : A → Law B) :
    H (draw p q) = H p + E p (fun a => H (q a)) := by
  rw [H_eq,E_draw,H_eq,← E_add]
  apply E_eq
  intro a ha
  rw [H_eq,← E_const (q a) (-log (p.val a)),← E_add]
  apply E_eq
  intro b hb
  simp only [draw,Real.log_mul ha.ne' hb.ne',neg_add]

theorem H_pair (p : Law A) (q : Law B) : H (pair p q) = H p + H q := by
  rw [pair,H_draw,E_const]

end LogRank.Spread
