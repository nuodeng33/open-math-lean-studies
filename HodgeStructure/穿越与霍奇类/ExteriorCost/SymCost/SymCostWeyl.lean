import SymCostSix
import RectCapExact

/- The displacement of a Hodge circle in a standard A-type simple factor.
   The input is a family of binary rows, each with an upper bound on its
   signed permutation orbit. No catalog of allowable rows is provided. -/
namespace SymCost

open Finset
variable {n b t k r q : ℕ}

def Binary (x : Vec n) := ∀ i, x i = 1 ∨ x i = -1

def WeylRow (b : ℕ) (x : Vec n) :=
  Binary x ∧ ∃ S, HasSigns x S ∧ #S ≤ 2*b

def Threshold (n t b : ℕ) : Prop :=
  b < n.choose (t+1) ∧ (n % 2 = 0 → 2*b < n.choose (n/2))

theorem neg_fibre (x : Vec n) : fibre (-x) 1 = fibre x (-1) := by
  ext i
  rw [mem_fibre,mem_fibre,Pi.neg_apply,neg_eq_iff_eq_neg]

theorem opposite_sign {x : Vec n} (hx : Binary x) (i : Fin n) :
    x i = -1 ↔ ¬x i = 1 := by
  rcases hx i with h | h <;> rw [h] <;> norm_num

theorem fibre_pair {x : Vec n} (hx : Binary x) :
    #(fibre x 1) + #(fibre x (-1)) = n := by
  have h : fibre x (-1) = univ.filter (fun i => ¬x i = 1) := by
    ext i; simp only [mem_fibre,mem_filter,mem_univ,true_and,opposite_sign hx i]
  rw [h]
  unfold fibre
  rw [card_filter_add_card_filter_not,card_univ,Fintype.card_fin]

theorem binary_small {x : Vec n} (hx : WeylRow b x) (ht : Threshold n t b) :
    #(fibre x 1) ≤ t ∨ #(fibre x (-1)) ≤ t := by
  obtain ⟨hs,S,hw,hc⟩ := hx
  have he := fibre_pair hs
  by_cases same : #(fibre x 1) = #(fibre x (-1))
  · have h := perms_card hw.1 1
    rw [show #(fibre x 1) = n/2 by omega] at h
    exact ((ht.2 (by omega)).not_ge (h.trans hc)).elim
  have h := count_both_signs hw 1 (by rw [neg_fibre];exact same)
  by_contra! hu
  have hc' : n.choose (t+1) ≤ n.choose #(fibre x 1) :=
    choose_inside (by omega) (by omega)
  have h0 := ht.1
  omega

variable {τ : Type*}

def mass (s : Finset τ) (f : τ → Vec n) (i : Fin n) : ℚ := ∑ a ∈ s, f a i

def occurrences (s : Finset τ) (f : τ → Vec n) (i : Fin n) (v : ℚ) :=
  #(s.filter fun a => f a i = v)

theorem mass_eq (s : Finset τ) (f : τ → Vec n) (h : ∀ a ∈ s, Binary (f a)) (i : Fin n) :
    mass s f i = 2*(occurrences s f i 1 : ℚ) - #s := by
  have hv (a : τ) (ha : a ∈ s) : f a i = (if f a i = 1 then (2:ℚ) else 0) - 1 := by
    rcases h a ha i with e | e <;> rw [e] <;> norm_num
  unfold mass
  rw [sum_congr rfl hv,sum_sub_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,
    nsmul_eq_mul,mul_one,mul_comm]
  rfl

theorem hits (s : Finset τ) (f : τ → Vec n) (h : ∀ a ∈ s, Binary (f a))
    (i : Fin n) (hr : mass s f i = r) :
    #s = r + 2*occurrences s f i (-1) := by
  have hn : occurrences s f i (-1) = #(s.filter fun a => ¬f a i = 1) := by
    unfold occurrences
    congr 1
    ext a
    by_cases ha : a ∈ s
    · simp [ha,opposite_sign (h a ha) i]
    · simp [ha]
  have hp : occurrences s f i 1 + occurrences s f i (-1) = #s := by
    rw [hn];exact card_filter_add_card_filter_not _
  rw [mass_eq s f h] at hr
  have hc : 2*occurrences s f i 1 = r + #s := by
    have hq : 2*(occurrences s f i 1 : ℚ) = (r : ℚ) + #s := by linarith
    exact_mod_cast hq
  omega

theorem misses (s : Finset τ) (f : τ → Vec n) (h : ∀ a ∈ s, Binary (f a))
    (hk : #s = r+2*q) (i : Fin n) (hr : mass s f i = -(r : ℚ)) :
    occurrences s f i 1 = q := by
  rw [mass_eq s f h] at hr
  have hc : 2*occurrences s f i 1 + r = #s := by
    have hq : 2*(occurrences s f i 1 : ℚ) + r = #s := by linarith
    exact_mod_cast hq
  omega

end SymCost
