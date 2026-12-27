module

public import LogRank.GraphMeet

/-! A rank lower bound for graphs excluding a fixed clique can be
used at an arbitrarily large order. The order need not be dyadic. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Grid

open Finset LogRank.Positive Correlation
variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {f : X → Y → Bool} {b : Bool} {n m k D R : ℕ}

variable {t s N : ℕ}

variable {q d a p : ℕ}

def Exponent (N d p : ℕ) : Prop :=
  ∀ g : Layer N, Function.swap g = g → (∀ i, g i i = true) →
    (bitMatrix g).rank^p ≤ N → Clique g d

def Often (d p : ℕ) : Prop := ∀ B : ℕ, ∃ N : ℕ, B ≤ N ∧ Exponent N d p

theorem Exponent.pull (h : Exponent N d p) (ha : N ≤ m) (g : Layer m)
    (hs : Function.swap g = g) (hd : ∀ i, g i i = true) (hr : (bitMatrix g).rank^p ≤ N) :
    Clique g d := by
  let a := Fin.castLEEmb ha
  let u (i j : Fin N) := g (a i) (a j)
  have hu : Function.swap u = u := by
    funext i j
    exact congrFun (congrFun hs (a i)) (a j)
  obtain ⟨l,hl⟩ := h u hu (fun i => hd _) ((Nat.pow_le_pow_left
    (rank_pullInputs g a a) p).trans hr)
  exact ⟨l.trans a,hl⟩

theorem Exponent.shared (e : Exponent N d p) (ha : N ≤ 2^(t*n))
    (hr : (((R+1)^2)^t)^p ≤ N) : Shared R t n d := by
  intro g hs hd hg
  apply (common_iff g).mpr
  exact e.pull ha _ (conjunction_symm g hs) (conjunction_diag g hd)
    ((Nat.pow_le_pow_left (conjunction_rank g hg) p).trans hr)

theorem place_order (hn : 0 < n) (hN : 2^n ≤ N) :
    ∃ t : ℕ, 0 < t ∧ N ≤ 2^(t*n) ∧ t*n ≤ 2*Nat.log 2 N := by
  let q := Nat.log 2 N
  let t := q/n+1
  have he : n ≤ q := by
    have hx := Nat.log_mono_right (b := 2) hN
    rwa [Nat.log_pow (by decide)] at hx
  have hu : q < t*n := (Nat.div_lt_iff_lt_mul hn).mp (Nat.lt_succ_self _)
  refine ⟨t,Nat.succ_pos _,(lt_two_height _).le.trans (Nat.pow_le_pow_right (by decide) hu),?_⟩
  change t*n ≤ 2*q
  rw [show t=q/n+1 from rfl,Nat.add_mul,Nat.one_mul]
  have := Nat.div_mul_le_self q n
  omega

theorem Often.shared (e : Often d p) (hn : 0 < n) (h : 4*height R*p ≤ n) :
    ∃ t, 0 < t ∧ Shared R t n d := by
  obtain ⟨N,hN,hg⟩ := e (2^n)
  obtain ⟨t,ht,h₁,h₂⟩ := place_order hn hN
  refine ⟨t,ht,hg.shared h₁ ?_⟩
  have hu : (R+1)^2 ≤ 2^(2*height R) := by
    have hk : R+1 ≤ 2^(height R) := lt_two_height _
    apply (Nat.pow_le_pow_left hk 2).trans
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  apply (Nat.pow_le_pow_left (Nat.pow_le_pow_left hu t) p).trans
  rw [← pow_mul,← pow_mul]
  apply le_trans _ (Nat.pow_log_le_self 2 (show N ≠ 0 by have := Nat.two_pow_pos n; omega))
  apply Nat.pow_le_pow_right (by decide)
  have he := (Nat.mul_le_mul_left t h).trans h₂
  rw [show t*(4*height R*p) = 2*(2*height R*(t*p)) by ring] at he
  omega

end LogRank.Grid
