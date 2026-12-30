import KSFinalRnBatch

namespace KSFinal
noncomputable section
namespace Rounding
open SurfaceBridge Helly Surface CellCost Dyadic.Fermat Dyadic.Fermat.Letter

open scoped Classical

variable {a : ℕ} {ι : Type}

variable {S : ι→Word} {n : ι→ℕ} {I : Finset ι} {p : Price a} {ε : ℝ}

def tariff (t : Value a) (ht : Test t) : Price a :=
  ⟨fun S => (payoff t S:ℝ),
    fun _ _ => by simp,
    fun S n h => by
      have hx : payoff t S≤(n:ℤ) := (le_abs_self _).trans (h.lower ht)
      change (payoff t S:ℝ)≤(n:ℝ)
      exact_mod_cast hx⟩

theorem tariff_value (t : Value a) (ht : Test t) (S : Word) :
    quote (tariff t ht) S=(payoff t S:ℝ) := rfl

theorem legalize (h : ∀ i∈I, close p ε (S i) (n i))
    (he : (max 2 a:ℕ)*ε<1) (hn : 0≤ε)
    (hb : ∀ i∈I, Best a (S i) (n i)) :
    ∃ q : Price a, ∀ i∈I, quote q (S i)=(n i:ℝ) := by
  obtain ⟨t,ht,hx⟩ := precise h he hn hb
  refine ⟨tariff t ht,?_⟩
  intro i hi
  rw [tariff_value,hx i hi,Int.cast_natCast]

theorem all_prices (h : ∀ i∈I, Best a (S i) (n i)) :
    (∃ q : Price a, ∀ i∈I, quote q (S i)=(n i:ℝ)) ↔
    Best a (∑ i∈I,S i) (∑ i∈I,n i) := by
  constructor
  · rintro ⟨q,hq⟩
    exact integer_cert (p:=q) (ε:=0) (fun i hi => by rw [close,hq i hi,add_zero])
      (by simp) (fun i hi => (h i hi).1)
  intro hx
  obtain ⟨t,ht,he⟩ := (batch_iff (S:=S) (n:=n) (I:=I) (a:=a) fun i hi => (h i hi).1).mp hx
  refine ⟨tariff t ht,?_⟩
  intro i hi
  rw [tariff_value,payoff_eq,show score t (signal a (S i))=(n i:ℤ) from he i hi,Int.cast_natCast]

theorem approx_iff (h : ∀ i∈I, Best a (S i) (n i)) (hn : 0≤ε)
    (he : (max 2 a:ℕ)*ε<1) :
    (∃ q : Price a, ∀ i∈I, close q ε (S i) (n i)) ↔
    Best a (∑ i∈I,S i) (∑ i∈I,n i) := by
  refine ⟨fun ⟨_,hh⟩ => threshold_bound hh he hn h,?_⟩
  intro hb
  obtain ⟨q,hq⟩ := (all_prices h).mpr hb
  exact ⟨q,fun i hi => by rw [close,hq i hi];linarith⟩

end Rounding
end
end KSFinal
