import KSFinalHlExact
import KSFinalSbConclusion

namespace KSFinal
noncomputable section
namespace Rounding
open SurfaceBridge Helly Surface CellCost Dyadic.Fermat Dyadic.Fermat.Letter

open scoped Classical

variable {a : ℕ} {ι : Type}

abbrev Price (a : ℕ) := Quotes (Build a)
def close (p : Price a) (ε : ℝ) (S : Word) (n : ℕ) :=
  (n:ℝ)≤quote p S+ε

variable {S : ι→Word} {n : ι→ℕ} {I : Finset ι} {p : Price a} {ε : ℝ}

theorem bound (h : ∀ i∈I, close p ε (S i) (n i)) :
    ((∑ i∈I,n i:ℕ):ℝ)≤quote p (∑ i∈I,S i)+I.card*ε := by
  have he := Finset.sum_le_sum (s:=I) (f:=fun i => (n i:ℝ))
    (g:=fun i => quote p (S i)+ε) (fun i hi => h i hi)
  simpa only [Nat.cast_sum,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,map_sum] using he

theorem integer_cert (h : ∀ i∈I, close p ε (S i) (n i))
    (he : (I.card:ℝ)*ε<1) (hb : ∀ i∈I, Build a (S i) (n i)) :
    Best a (∑ i∈I,S i) (∑ i∈I,n i) := by
  refine ⟨build_all hb,?_⟩
  intro k hk
  have hx := bound h
  have hh := allowed p hk
  have hlt : ((∑ i∈I,n i:ℕ):ℝ)<((k+1:ℕ):ℝ) := by push_cast at *; linarith
  exact Nat.le_of_lt_succ (by exact_mod_cast hlt)

theorem threshold_bound (h : ∀ i∈I, close p ε (S i) (n i))
    (he : (max 2 a:ℕ)*ε<1) (hn : 0≤ε)
    (hb : ∀ i∈I, Best a (S i) (n i)) :
    Best a (∑ i∈I,S i) (∑ i∈I,n i) := by
  rw [additivity hb]
  intro J hj hc
  have hε : (J.card:ℝ)*ε<1 :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hn).trans_lt he
  exact integer_cert (fun i hi => h i (hj hi)) hε (fun i hi => (hb i (hj hi)).1)

theorem precise (h : ∀ i∈I, close p ε (S i) (n i))
    (he : (max 2 a:ℕ)*ε<1) (hn : 0≤ε)
    (hb : ∀ i∈I, Best a (S i) (n i)) :
    ∃ t : Value a, Test t ∧ ∀ i∈I, payoff t (S i)=(n i:ℤ) :=
  (batch_iff (S:=S) (n:=n) (I:=I) (a:=a) fun i hi => (hb i hi).1).mp
    (threshold_bound h he hn hb)

end Rounding
end
end KSFinal
