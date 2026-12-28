module

public import LogRank.FastInvRadius
public import LogRank.FastInvCircle

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast

open Equiv Finset Matrix Jet Compression
open scoped Classical ComplexConjugate

variable {N a b : ℕ}

abbrev Node (N : ℕ) := Fin (N+1) × Fin (N+1)

structure Rule (N : ℕ) where
  w : Node N → ℝ
  z : Node N → ℂ
  pos : ∀ i, 0 ≤ w i
  mom : ∀ a b : ℕ, a ≤ N → b ≤ N →
    ∑ i, (w i : ℂ) * ((z i)^a * (conj (z i))^b) =
      if a = b then (a.factorial : ℂ) else 0

theorem rule_exists (N : ℕ) : Nonempty (Rule N) := by
  obtain ⟨d,p,hd,hp,he⟩ := radius N
  let ζ := Complex.exp (2 * Real.pi * Complex.I / (N+1:ℕ))
  have hζ : IsPrimitiveRoot ζ (N+1) := Complex.isPrimitiveRoot_exp _ (by omega)
  refine ⟨fun i => p i.1 / (N+1:ℕ),
    fun i => (Real.sqrt (d i.1):ℂ) * ζ ^ i.2.val,
    fun i => div_nonneg (hp _) (by positivity),?_⟩
  intro a b ha hb
  rw [Fintype.sum_prod_type]
  have hm (i : Fin (N+1)) :
      (∑ j : Fin (N+1), ((p i / (N+1:ℕ) : ℝ) : ℂ) *
        ((((Real.sqrt (d i)):ℂ) * ζ ^ j.val)^a *
         (conj ((Real.sqrt (d i):ℂ) * ζ ^ j.val))^b)) =
      if a = b then ((p i * d i ^ a:ℝ):ℂ) else 0 := by
    trans (((p i / (N+1:ℕ) : ℝ) : ℂ) *
        ((Real.sqrt (d i):ℂ)^a * (Real.sqrt (d i):ℂ)^b)) *
        ∑ j : Fin (N+1), (ζ ^ j.val)^a * (conj (ζ ^ j.val))^b
    · rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [map_mul,Complex.conj_ofReal,mul_pow,mul_pow]
      ring
    rw [circle hζ ha hb]
    split
    · next h =>
      subst b
      rw [← mul_pow,← sq,← Complex.ofReal_pow,Real.sq_sqrt (hd i),Complex.ofReal_div,
        Complex.ofReal_natCast,Complex.ofReal_mul,Complex.ofReal_pow]
      field_simp
    rw [mul_zero]
  simp only [hm]
  split
  · next h =>
      simp only [h,← Complex.ofReal_sum,he b hb,Complex.ofReal_natCast]
  · simp

def rule (N : ℕ) := Classical.choice (rule_exists N)

variable {I : Type} [Fintype I]

abbrev Nodes (I : Type) (N : ℕ) := I → Node N

def prob (x : Nodes I N) := ∏ i, (rule N).w (x i)

omit [Fintype I] in
def coord (x : Nodes I N) (i : I) := (rule N).z (x i)

theorem prob_nn (x : Nodes I N) : 0 ≤ prob x := prod_nonneg fun _ _ => (rule N).pos _

def mean (N : ℕ) (f : (I → ℂ) → ℂ) :=
  ∑ x : Nodes I N, (prob x:ℂ) * f (coord x)

theorem mean_product (u v : I → ℕ) (hu : ∀ i, u i ≤ N) (hv : ∀ i, v i ≤ N) :
    mean N (fun g => ∏ i, g i ^ u i * (conj (g i)) ^ v i) =
      ∏ i, if u i = v i then ((u i).factorial:ℂ) else 0 := by
  trans ∏ i, ∑ j : Node N, ((rule N).w j : ℂ) *
       (((rule N).z j) ^ u i * (conj ((rule N).z j)) ^ v i)
  · rw [Fintype.prod_sum]
    simp only [mean,prob,coord,Complex.ofReal_prod,prod_mul_distrib]
  exact prod_congr rfl fun i _ => (rule N).mom _ _ (hu i) (hv i)

end LogRank.Square.Fast
