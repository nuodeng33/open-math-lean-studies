import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
Linear filtering over characteristic zero. A sum of commuting
involutions has a known finite list of possible eigenvalues. The
proof uses successive sums and differences, without eigenbases.
-/
namespace KSSpectrum
open Finset

variable {K I M : Type*} [Field K] [AddCommGroup M] [Module K M]

def poly (f : Module.End K M) : List K → Module.End K M
  | [] => LinearMap.id
  | r :: rs => f.comp (poly f rs) - r • poly f rs

def value (s : K) : List K → K
  | [] => 1
  | r :: rs => (s-r) * value s rs

theorem poly_cons (f : Module.End K M) (r : K) (rs : List K) (x : M) :
    poly f (r::rs) x = f (poly f rs x) - r • poly f rs x := rfl

theorem eval (f : Module.End K M) (x : M) (s : K) (hx : f x = s • x) (rs : List K) :
    poly f rs x = value s rs • x := by
  induction rs with
  | nil => rw [value,one_smul]; rfl
  | cons a rs ih =>
    rw [poly_cons,ih,map_smul,hx,value,smul_smul,smul_smul,
        ← sub_smul,mul_comm _ s, sub_mul]

theorem roots_exact (s : K) (rs : List K) : value s rs = 0 ↔ s ∈ rs := by
  induction rs with
  | nil => simp [value]
  | cons a rs ih => rw [value,mul_eq_zero,sub_eq_zero,ih,List.mem_cons]

def roots (K : Type*) [Field K] (n : ℕ) :=
    (List.range (n+1)).map (fun k : ℕ => (2:K)*n-4*k)

def slope (K : Type*) [Field K] (r n : ℕ) := (r:K) + 2*n - 4

theorem separated [CharZero K] (r n : ℕ) (hr : 4 < r) : value (slope K r n) (roots K n) ≠ 0 := by
  intro h
  obtain ⟨j,_,hj⟩ := List.mem_map.mp ((roots_exact _ _).mp h)
  have he : ((r + 4*j : ℕ) : K) = 4 := by
    push_cast
    unfold slope at hj
    linear_combination -hj
  have hN : r + 4*j = 4 := by exact_mod_cast he
  omega

variable [DecidableEq I]
variable (R : I → Module.End K M)
variable (sq : ∀ i x, R i (R i x) = x)
variable (comm : ∀ i j x, R i (R j x) = R j (R i x))

def Joint (s : Finset I) (x : M) := ∀ i ∈ s, R i x = x ∨ R i x = -x

include sq comm in
theorem addJoint {s : Finset I} {x : M} (h : Joint R s x) (i : I) :
    Joint R (insert i s) (x + R i x) := by
  intro j hj
  rw [map_add]
  rcases mem_insert.mp hj with e|u
  · subst j
    left
    rw [sq,add_comm]
  rw [comm j]
  rcases h j u with a|a
  · exact Or.inl (by rw [a])
  · exact Or.inr (by rw [a,map_neg,neg_add])

include sq comm in
theorem subJoint {s : Finset I} {x : M} (h : Joint R s x) (i : I) :
    Joint R (insert i s) (x - R i x) := by
  intro j hj
  rw [map_sub]
  rcases mem_insert.mp hj with e|u
  · subst j
    right
    rw [sq,neg_sub]
  rw [comm j]
  rcases h j u with a|a
  · exact Or.inl (by rw [a])
  · exact Or.inr (by rw [a,map_neg,neg_sub'])

include sq comm in
theorem splitAll [CharZero K] (s : Finset I) (f : Module.End K M)
    (h : ∀ x, Joint R s x → f x = 0) (x : M) : f x = 0 := by
  induction s using Finset.induction_on with
  | empty => exact h x (by simp [Joint])
  | insert i s _ ih =>
    apply ih
    intro y hy
    have a := h _ (addJoint R sq comm hy i)
    have b := h _ (subJoint R sq comm hy i)
    rw [map_add] at a
    rw [map_sub,sub_eq_zero] at b
    rw [← b,← two_smul K] at a
    exact (smul_eq_zero.mp a).resolve_left (by norm_num)

variable [Fintype I]

def band : Module.End K M := (-2:K) • ∑ i, R i

omit [DecidableEq I] in
theorem band_apply (x : M) : band R x = (-2:K) • ∑ i, R i x := by
  rw [band,LinearMap.smul_apply,LinearMap.sum_apply]

omit [DecidableEq I] in
theorem spectrum {x : M} (h : Joint R univ x) :
    ∃ r ∈ roots K (Fintype.card I), band R x = r • x := by
  classical
  let s := univ.filter (fun i => R i x = x)
  have hs : s.card < Fintype.card I + 1 := Nat.lt_add_one_of_le (card_le_univ _)
  have hsum : (∑ i, R i x) = ∑ i, ((if R i x = x then (2:K) • x else 0) - x) := by
    refine sum_congr rfl fun i _ => ?_
    by_cases e : R i x = x
    · rw [ite_eq_left e, e, two_smul, add_sub_cancel_right]
    · rw [ite_eq_right e,zero_sub]
      exact (h i (mem_univ _)).resolve_left e
  refine ⟨2*Fintype.card I - 4*s.card, List.mem_map.mpr ⟨s.card,List.mem_range.mpr hs,rfl⟩,?_⟩
  rw [band_apply,hsum,sum_sub_distrib,←sum_filter,sum_const,sum_const,card_univ]
  change (-2:K) • (s.card • ((2:K) • x) - (Fintype.card I) • x) = _
  rw [← Nat.cast_smul_eq_nsmul K,← Nat.cast_smul_eq_nsmul K,smul_smul,←sub_smul,smul_smul]
  congr 1
  ring

include sq comm in
theorem vanish [CharZero K] (x : M) : poly (band R) (roots K (Fintype.card I)) x = 0 := by
  apply splitAll R sq comm univ
  intro y hy
  obtain ⟨r,hr,he⟩ := spectrum R hy
  rw [eval _ _ _ he,(roots_exact _ _).mpr hr,zero_smul]

end KSSpectrum
