import SignedLoop
import Mathlib.Data.Int.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! The extra cost of odd support. The winding model is the one in
SignedLoop.reciprocal_test. A zero exponent on the required support is forbidden. -/

namespace SignedLoop

set_option autoImplicit false

def Cost (l : List ℤ) : ℕ := (l.map Int.natAbs).sum
def Recip (l : List ℤ) : ℚ := (l.map fun (z : ℤ) => (z : ℚ)⁻¹).sum
def Full (l : List ℤ) : Prop := ∀ z ∈ l, z ≠ 0

@[simp] theorem cost_cons (z : ℤ) (l : List ℤ) :
    Cost (z :: l) = z.natAbs + Cost l := by simp [Cost]

@[simp] theorem rec_cons (z : ℤ) (l : List ℤ) :
    Recip (z :: l) = (z : ℚ)⁻¹ + Recip l := by simp [Recip]

@[simp] theorem full_cons (z : ℤ) (l : List ℤ) :
    Full (z :: l) ↔ z ≠ 0 ∧ Full l := by simp [Full]

theorem cost_ge_length {l : List ℤ} (h : Full l) : l.length ≤ Cost l := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := (full_cons _ _).mp h
    rw [cost_cons, List.length_cons]
    have t := Int.natAbs_pos.mpr ha
    specialize ih hl
    omega

private theorem cost_small {l : List ℤ} (h : Full l)
    (hc : Cost l ≤ l.length + 1) :
    ∃ u : ℤ, 2 * Recip l = (u : ℚ) ∧
      (Cost l = l.length → (u - 2 * (l.length : ℤ)) % 4 = 0) ∧
      (Cost l = l.length + 1 → u % 2 = 1) := by
  induction l with
  | nil => exact ⟨0, by norm_num [Recip], by simp, by simp [Cost]⟩
  | cons z l ih =>
    obtain ⟨hz, hl⟩ := (full_cons _ _).mp h
    have hn := Int.natAbs_pos.mpr hz
    have lb := cost_ge_length hl
    simp only [cost_cons, List.length_cons] at hc ⊢
    obtain ⟨u,hu,h0,h1⟩ := ih hl (by omega)
    have hv : z.natAbs = 1 ∨ z.natAbs = 2 := by omega
    rcases hv with h | h
    · rcases Int.natAbs_eq_iff.mp h with rfl | rfl
      · refine ⟨u+2, ?_, by omega, by omega⟩
        norm_num
        linarith
      · refine ⟨u-2, ?_, by omega, by omega⟩
        norm_num
        linarith
    · rcases Int.natAbs_eq_iff.mp h with rfl | rfl
      · refine ⟨u+1, ?_, by omega, by omega⟩
        norm_num
        linarith
      · refine ⟨u-1, ?_, by omega, by omega⟩
        norm_num
        linarith

theorem odd_lower {l : List ℤ} (h : Full l) (hz : Recip l = 0)
    (ho : Odd l.length) : l.length + 2 ≤ Cost l := by
  by_contra! he
  obtain ⟨u,hu,h0,h1⟩ := cost_small h (by omega)
  rw [hz, mul_zero] at hu
  have hs : u = 0 := by exact_mod_cast hu.symm
  have lb := cost_ge_length h
  rw [Nat.odd_iff] at ho
  omega

def WindingCosts (n : ℕ) : Set ℕ :=
  {b | ∃ l : List ℤ, Full l ∧ Recip l = 0 ∧ l.length = n ∧ Cost l = b}

private theorem append_pair {n c : ℕ} (h : c ∈ WindingCosts n) :
    c + 2 ∈ WindingCosts (n + 2) := by
  obtain ⟨l,hf,hr,hl,hc⟩ := h
  refine ⟨1 :: -1 :: l, by simp [hf], by simp [hr], by simp [hl], ?_⟩
  simp [hc]
  omega

theorem even_cost (k : ℕ) : IsLeast (WindingCosts (2*k)) (2*k) := by
  have mem (a : ℕ) : 2*a ∈ WindingCosts (2*a) := by
    induction a with
    | zero => exact ⟨[], by simp [Full], rfl, rfl, rfl⟩
    | succ a h => simpa [Nat.mul_succ] using append_pair h
  refine ⟨mem k, ?_⟩
  rintro _ ⟨l,hf,_,hl,rfl⟩
  rw [← hl]
  exact cost_ge_length hf

theorem odd_cost (k : ℕ) : IsLeast (WindingCosts (2*k+3)) (2*k+5) := by
  have mem (a : ℕ) : 2*a+5 ∈ WindingCosts (2*a+3) := by
    induction a with
    | zero =>
      refine ⟨[1,-2,-2], by simp [Full], ?_, rfl, rfl⟩
      norm_num [Recip]
    | succ a h =>
      rw [show 2*(a+1)+5=2*a+5+2 by omega,show 2*(a+1)+3=2*a+3+2 by omega]
      exact append_pair h
  refine ⟨mem k, ?_⟩
  rintro _ ⟨l,hf,hr,hl,rfl⟩
  have t := odd_lower hf hr (by rw [Nat.odd_iff]; omega)
  omega

theorem forty_one : IsLeast (WindingCosts 41) 43 := odd_cost 19

theorem list_detect {n : ℕ} (r a : Vec (Fin n)) (hr : ∀ i, r i * r i = 1)
    (ha : pairing r a ≠ 0) (m : Fin n → ℤ) :
    Detect (Submodule.span ℚ {r}) a (fun i => (m i : ℚ)) ↔
    Full (List.ofFn m) ∧ Recip (List.ofFn m) = 0 := by
  rw [reciprocal_test _ _ _ hr ha]
  unfold Recip
  rw [List.map_ofFn, List.sum_ofFn]
  simp [Full, List.mem_ofFn]


theorem detected_costs {n : ℕ} (r a : Vec (Fin n)) (hr : ∀ i, r i * r i = 1)
    (ha : pairing r a ≠ 0) :
    {c | ∃ m : Fin n → ℤ,
      Detect (Submodule.span ℚ {r}) a (fun i => (m i : ℚ)) ∧
      (∑ i, (m i).natAbs) = c} = WindingCosts n := by
  ext c
  constructor
  · rintro ⟨m,h,rfl⟩
    obtain ⟨hf,hz⟩ := (list_detect r a hr ha m).mp h
    refine ⟨List.ofFn m,hf,hz,List.length_ofFn,?_⟩
    unfold Cost
    rw [List.map_ofFn, List.sum_ofFn]
    rfl
  · rintro ⟨l,hf,hz,hl,rfl⟩
    subst n
    refine ⟨l.get,(list_detect r a hr ha l.get).mpr ?_,?_⟩
    · simpa only [List.ofFn_get] using And.intro hf hz
    · have e : Cost (List.ofFn l.get) = ∑ i, (l.get i).natAbs := by
        unfold Cost
        rw [List.map_ofFn,List.sum_ofFn]
        rfl
      rw [List.ofFn_get] at e
      exact e.symm

theorem forty_one_detected (r a : Vec (Fin 41)) (hr : ∀ i, r i * r i = 1)
    (ha : pairing r a ≠ 0) :
    IsLeast {c | ∃ m : Fin 41 → ℤ,
      Detect (Submodule.span ℚ {r}) a (fun i => (m i : ℚ)) ∧
      (∑ i, (m i).natAbs) = c} 43 := by
  rw [detected_costs _ _ hr ha]
  exact forty_one

end SignedLoop
