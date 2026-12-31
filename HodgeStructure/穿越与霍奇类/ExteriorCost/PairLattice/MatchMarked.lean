import MatchDictionary
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Prime.Basic

noncomputable section

namespace PairLattice

variable {ι V : Type*} [Fintype ι] [LinearOrder ι]
    {h : V → ℤ} {b : V → V → ℤ}

def integral (h : V → ℤ) (b : V → V → ℤ) (x : ι → V) (q : Match ι) : ℤ :=
  ∏ i, if q.val i = i then h (x i)
        else if i < q.val i then b (x i) (x (q.val i)) else 1

theorem reduce (p : ℕ) [Fact p.Prime] (x : ι → V) (q : Match ι) :
    (integral h b x q : ZMod p) =
       readout (fun i => (h i : ZMod p)) (fun i j => (b i j : ZMod p)) x q := by
  unfold integral readout
  rw [Int.cast_prod]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hm : q.val i = i
  · simp [entry,hm]
  by_cases hn : i < q.val i <;> simp [entry,hm,hn]

structure Marked (h : V → ℤ) (b : V → V → ℤ) where
  f : V
  unit : h f=1
  odd : Fin 10 → V
  odd_kill : ∀ i, h (odd i)=0
  diag : ∀ i, b (odd i) (odd i)= -2
  orth : ∀ i j, i ≠ j → b (odd i) (odd j)=0
  even : Fin 10 → Bool → V
  even_kill : ∀ i t, h (even i t) % 2=0
  paired : ∀ i, b (even i false) (even i true) % 2=1
  away : ∀ i j u v, i ≠ j → b (even i u) (even j v) % 2=0

theorem mod_two {m : ℤ} (h : m%2=0) : (m : ZMod 2) = 0 := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
  change (2:ℤ) ∣ m
  omega

def dictionary (d : Marked h b) (p : ℕ) [hp : Fact p.Prime] :
    Dictionary (fun x => (h x : ZMod p)) (fun x y => (b x y : ZMod p)) := by
  by_cases he : p=2
  · subst p
    refine ⟨d.f,d.even,by simp [d.unit],?_,?_,?_⟩
    · intro i t; exact mod_two (d.even_kill i t)
    · intro i j u v hij
      by_contra! hn
      exact hij (mod_two (d.away i j u v hn))
    · intro i hn
      have hs := d.paired i
      have he := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hn
      change (2:ℤ) ∣ _ at he
      omega
  · refine ⟨d.f,fun i _ => d.odd i,by simp [d.unit],?_,?_,?_⟩
    · intro i _; simp [d.odd_kill]
    · intro i j _ _ hij
      by_contra! hn
      simp [d.orth i j hn] at hij
    · intro i hn
      rw [d.diag] at hn
      have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hn
      have hh : (p : ℤ) ∣ 2 := by simpa using (dvd_neg.mp hd)
      have hp0 := hp.out.two_le
      have := Int.le_of_dvd (by decide : (0:ℤ)<2) hh
      omega

end PairLattice
