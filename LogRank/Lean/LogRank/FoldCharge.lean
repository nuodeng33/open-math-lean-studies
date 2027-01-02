module

public import LogRank.FoldSum
public import LogRank.FoldChargeBase

/-! The old bill occurs in both charts and is subtracted exactly once. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Fold

open Finset Matrix Jet Grade
open scoped Classical

open Compression

variable {Z X V I : Type} [Fintype Z] [Fintype V] [Fintype I]
    {w : Z → ℕ} {z : X → Z → ℝ} {u : V → ℕ} {v : I → ℕ}
    {p : X → V → ℝ} {q : X → I → ℝ}
    {G B c b K j t l : ℕ} {β : ℝ}

omit [Fintype I] in
theorem common_bill (f : Z ↪ I) (hv : ∀ a, v (f a) = w a)
    (hq : ∀ x a, q x (f a) = β^j * z x a) (b G : ℕ) (x : X) :
    en (WeightToll.bill b G (v ∘ f) (q x ∘ f)) =
      (β^2)^j * en (WeightToll.bill b G w (z x)) := by
  have he : q x ∘ f = β^j • z x := funext (hq x)
  rw [show v ∘ f = w from funext hv,he,bill_scale]

theorem Charge.single (hu : RangeOK u G) (hp : Width B c u p)
    (he : ∀ x, en (WeightToll.bill b G u (p x)) ≤ (β^2)^j *
      (en (WeightToll.bill b G w (z x)) + (j:ℝ)*((b:ℝ)^2*(K:ℝ)^4001))) :
    Charge w z u p G B c b K j β 1 := by
  refine ⟨hu,?_,?_⟩
  · exact le_trans hp (by norm_num)
  simpa only [Nat.cast_one,one_mul] using he

theorem glue_charge (e : Z ↪ V) (f : Z ↪ I)
    (hu : ∀ a, u (e a) = w a) (hv : ∀ a, v (f a) = w a)
    (hp : ∀ x a, p x (e a) = β^j * z x a) (hq : ∀ x a, q x (f a) = β^j * z x a)
    (hc : Charge w z u p G B c b K j β t)
    (hn : Charge w z v q G B c b K j β 1) (hW : Width B c v q) :
    ∃ (A : Type) (_inst : Fintype A) (s : A → ℕ) (r : X → A → ℝ) (i : V ↪ A) (k : I ↪ A),
      Charge w z s r G B c b K j β (t+1) ∧
      (∀ a, s (i a) = u a) ∧ (∀ a, s (k a) = v a) ∧
      (∀ x a, r x (i a) = p x a) ∧ (∀ x a, r x (k a) = q x a) ∧
      e.trans i = f.trans k ∧ (∀ d, (inject d k)ᵀ * inject d i = inject d f * (inject d e)ᵀ) := by
  obtain ⟨A,inst,s,r,i,k,hs,hi,hk,hri,hrk,hik,hd,hm,hbill⟩ :=
    glue_exact e f hc.1 hn.1 (fun a => (hu a).trans (hv a).symm)
      (fun x a => (hp x a).trans (hq x a).symm) B c b
  refine ⟨A,inst,s,r,i,k,⟨hs,?_,?_⟩,hi,hk,hri,hrk,hik,hd⟩
  · apply (le_add_of_nonneg_right (sum_nonneg fun a _ =>
      letter_mass_nn B c v q (f a))).trans
    rw [hm,Nat.cast_add,Nat.cast_one]
    exact (add_le_add hc.2.1 hW).trans_eq (by ring)
  intro x
  have hx := hbill x
  rw [common_bill f hv hq] at hx
  refine le_of_add_le_add_right (hx.trans_le ?_)
  rw [Nat.cast_add,Nat.cast_one]
  exact (add_le_add (hc.2.2 x) (hn.2.2 x)).trans_eq (by rw [Nat.cast_one]; ring)

end LogRank.Fold
