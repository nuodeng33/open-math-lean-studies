import IntegralBasis
import Mathlib.Data.Fintype.Powerset

namespace BitWindows.Bits

variable {W X Y J : Type*} [AddCommGroup W] [AddCommGroup Y]
  {B : Bits W X} {k : ℕ} {v : (X → ℤ) → Y}

def pair (v : (X → ℤ) → Y) (f : X → ℤ) : (X → ℤ) × Y := (f,v f)

theorem pairLocal (h : B.Coherent v k) : B.Coherent (pair v) k := by
  intro A ha
  obtain ⟨f,hf⟩ := h A ha
  refine ⟨(AddMonoidHom.id _).prod f,?_⟩
  intro l hl hs
  exact Prod.ext rfl (hf l hl hs)

theorem weight (hk : 1 ≤ k) (B : Bits W X) (v : (X → ℤ) → Y) (l : List W) (x : X) :
    (B.extend k (pair v) l).1 x = (2 : ℤ)^(l.length-k) * B.mon l x := by
  by_cases hl : l.length ≤ k
  · rw [B.short k (pair v) hl,Nat.sub_eq_zero_of_le hl,pow_zero,one_mul]
    rfl
  match l with
  | [] => simp at hl
  | [_] => simp at hl; omega
  | a::b::t =>
    simp only [List.length_cons] at hl ⊢
    rw [B.long k (pair v) a b (by omega),Prod.fst_sub,Prod.fst_add,Pi.sub_apply,
      Pi.add_apply,weight hk B v (a::t),weight hk B v (b::t),weight hk B v ((a+b)::t)]
    have hlen : t.length+1+1-k = (t.length+1-k)+1 := by omega
    simp only [List.length_cons]
    rw [← mul_add, ← mul_sub, ← Pi.add_apply, ← Pi.sub_apply,B.identity,Pi.add_apply,
      hlen,pow_succ]
    ring
termination_by l.length
decreasing_by all_goals simp

variable [DecidableEq J] {b : J → W}

def realizes (B : Bits W X) (b : J → W) : Prop :=
  ∀ t : Finset J, ∃ x : X, ∀ i, B.bit (b i) x = if i ∈ t then 1 else 0

theorem evaluate {x : X} {t : Finset J}
    (hx : ∀ i, B.bit (b i) x = if i ∈ t then 1 else 0) (s : Finset J) :
    B.mon (s.toList.map b) x = if s ⊆ t then 1 else 0 := by
  unfold mon
  by_cases h : s ⊆ t
  · rw [ite_eq_left h]
    apply List.prod_eq_one
    intro r hr
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hr
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    exact (hx i).trans (ite_eq_left (h (Finset.mem_toList.mp hi)))
  · rw [ite_eq_right h]
    apply List.prod_eq_zero
    obtain ⟨i,hi,hout⟩ := Finset.not_subset.mp h
    exact List.mem_map.mpr ⟨b i,List.mem_map_of_mem (Finset.mem_toList.mpr hi),
      (hx i).trans (ite_eq_right hout)⟩

theorem triangular (hk : 1 ≤ k) (v : (X → ℤ) → Y) {x : X} {t : Finset J}
    (hx : ∀ i, B.bit (b i) x = if i ∈ t then 1 else 0) (s : Finset J) :
    (B.frame k (pair v) b s).1 x =
      (2 : ℤ)^(s.card-k) * (if s ⊆ t then 1 else 0) := by
  rw [frame,weight hk, evaluate hx, List.length_map,Finset.length_toList]

variable [Fintype J]

theorem independent (hk : 1 ≤ k) (hr : B.realizes b) (v : (X → ℤ) → Y)
    (z : Finset J → ℤ)
    (he : (∑ s, z s • B.frame k (pair v) b s).1 = 0) (t : Finset J) : z t = 0 := by
  induction t using Finset.strongInductionOn with
  | _ t ih =>
    obtain ⟨x,hx⟩ := hr t
    have h := congrFun he x
    simp only [Prod.fst_sum,Prod.smul_fst,Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,
      zsmul_eq_mul (α := ℤ),Int.cast_id,triangular hk v hx] at h
    rw [Finset.sum_eq_single_of_mem t (Finset.mem_univ t)] at h
    · rw [ite_eq_left (Finset.Subset.refl _),mul_one] at h
      exact (Int.mul_eq_zero.mp h).resolve_right (Int.pow_ne_zero (by decide))
    · intro s _ hne
      by_cases hs : s ⊆ t
      · rw [ih s (Finset.ssubset_iff_subset_ne.mpr ⟨hs,hne⟩),zero_mul]
      · rw [ite_eq_right hs,mul_zero,mul_zero]

theorem reflectsZero (hk : 1 ≤ k) (hr : B.realizes b) (v : (X → ℤ) → Y)
    {u : (X → ℤ) × Y} (hu : u ∈ words (B.frame k (pair v) b)) (hz : u.1 = 0) :
    u.2 = 0 := by
  obtain ⟨z,rfl⟩ := hu
  simp only [independent hk hr v z hz,zero_smul,Finset.sum_const_zero]
  rfl

end BitWindows.Bits
