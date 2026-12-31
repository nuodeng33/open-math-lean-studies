import SymCostCounts
namespace SymCost
open Finset
variable {n p t x : ℕ}

noncomputable def position (P : Finset (Fin n)) (i : Fin n) : ℕ :=
  if hi : i ∈ P then (P.equivFin ⟨i,hi⟩).val else 0

theorem position_lt {P : Finset (Fin n)} {i : Fin n} (hi : i ∈ P) :
    position P i < #P := by
  simp only [position,dite_eq_left hi]
  exact (P.equivFin ⟨i,hi⟩).isLt

theorem position_inj {P : Finset (Fin n)} {i j : Fin n} (hi : i ∈ P) (hj : j ∈ P)
    (h : position P i = position P j) : i = j := by
  simp only [position,dite_eq_left hi,dite_eq_left hj] at h
  exact congrArg Subtype.val (P.equivFin.injective (Fin.ext h))

noncomputable def visits (P : Finset (Fin n)) (t x : ℕ) (i : Fin n) : Finset ℕ :=
  (range x).image (fun v => (#P*v + position P i)/t)

noncomputable def slab (P : Finset (Fin n)) (t x a : ℕ) : Finset (Fin n) :=
  P.filter (fun i => a ∈ visits P t x i)

theorem slot_strict {m : ℕ} (ht : 0<t) (hm : t ≤ m) (i : ℕ) :
    StrictMono (fun v : ℕ => (m*v+i)/t) := by
  intro v w h
  have hv : (m*v+i)/t + 1 = (m*v+i+t)/t := (Nat.add_div_right _ ht).symm
  change (m*v+i)/t + 1 ≤ _
  rw [hv]
  have hw := Nat.mul_le_mul_left m (show v+1 ≤ w from h)
  rw [Nat.mul_add, mul_one] at hw
  exact Nat.div_le_div_right (by omega)

theorem visits_size (P : Finset (Fin n)) (ht : 0<t) (hm : t ≤ #P) (x : ℕ) (i : Fin n) :
    #(visits P t x i) = x := by
  rw [visits,card_image_of_injective _ (slot_strict ht hm _).injective,card_range]

theorem visits_in_range {P : Finset (Fin n)} (ht : 0<t) (hx : #P * x ≤ t*p)
    {i : Fin n} (hi : i ∈ P) {a : ℕ} (ha : a ∈ visits P t x i) : a < p := by
  obtain ⟨v,hv,rfl⟩ := mem_image.mp ha
  have he := Nat.mul_le_mul_left (#P) (show v+1 ≤ x from mem_range.mp hv)
  rw [Nat.mul_add,mul_one] at he
  rw [Nat.mul_comm t p] at hx
  apply (Nat.div_lt_iff_lt_mul ht).mpr
  have hi' := position_lt hi
  omega

theorem slot_count (P : Finset (Fin n)) (ht : 0<t) (hm : t ≤ #P)
    (hx : #P*x ≤ t*p) (i : Fin n) :
    #(univ.filter fun a : Fin p => i ∈ slab P t x a.val) =
      if i ∈ P then x else 0 := by
  by_cases h : i ∈ P
  · rw [ite_eq_left h]
    apply Eq.trans _ (visits_size P ht hm x i)
    rw [← card_image_of_injective _ (@Fin.val_injective p)]
    congr 1
    ext a
    constructor
    · intro ha
      obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
      exact (mem_filter.mp (mem_filter.mp hb).2).2
    · intro ha
      exact mem_image.mpr ⟨⟨a,visits_in_range ht hx h ha⟩,
        mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨h,ha⟩⟩,rfl⟩
  · simp [slab,h]

theorem slot_capacity (P : Finset (Fin n)) (ht : 0<t) (x a : ℕ) :
    #(slab P t x a) ≤ t := by
  classical
  let S := slab P t x a
  have h (i : Fin n) : ∃ v : ℕ, i ∈ S → (#P*v + position P i)/t = a := by
    by_cases hi : i ∈ S
    · obtain ⟨v,_,hv⟩ := mem_image.mp (mem_filter.mp hi).2
      exact ⟨v,fun _ => hv⟩
    · exact ⟨0,fun f => (hi f).elim⟩
  choose v hv using h
  let code := fun i => #P*v i + position P i
  have hb : #S ≤ #(range t) := by
    apply card_le_card_of_injOn fun i => code i % t
    · intro i _
      exact mem_range.mpr (Nat.mod_lt _ ht)
    intro i hi j hj e
    have h₁ : code i / t = a := hv i hi
    have h₂ : code j / t = a := hv j hj
    have h₃ : code i = code j := by
      have m₁ := Nat.div_add_mod (code i) t
      have m₂ := Nat.div_add_mod (code j) t
      change code i % t = code j % t at e
      rw [h₁,e] at m₁
      rw [h₂] at m₂
      exact m₁.symm.trans m₂
    have hi' : i ∈ P := (mem_filter.mp hi).1
    have hj' : j ∈ P := (mem_filter.mp hj).1
    apply position_inj hi' hj'
    have h₄ := congrArg (fun a => a % #P) h₃
    simpa only [code,Nat.mul_add_mod,Nat.mod_eq_of_lt (position_lt hi'),
      Nat.mod_eq_of_lt (position_lt hj')] using h₄
  simpa only [card_range] using hb

theorem prefix_size (P : Finset (Fin n)) (ht : 0<t) (hm : t ≤ #P)
    (x a : ℕ) (i : Fin n) (hi : i ∈ P) :
    #((range a).filter fun b => i ∈ slab P t x b) =
      #((range x).filter fun v => (#P*v + position P i)/t < a) := by
  rw [← card_image_of_injective ((range x).filter _) (slot_strict ht hm (position P i)).injective]
  congr 1
  ext b
  constructor
  · intro hb
    obtain ⟨h1,h2⟩ := mem_filter.mp hb
    obtain ⟨v,hv,rfl⟩ := mem_image.mp (mem_filter.mp h2).2
    exact mem_image.mpr ⟨v,mem_filter.mpr ⟨hv,mem_range.mp h1⟩,rfl⟩
  · intro hb
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hb
    obtain ⟨h1,h2⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨mem_range.mpr h2,mem_filter.mpr ⟨hi,mem_image.mpr ⟨v,h1,rfl⟩⟩⟩

theorem prefix_partition (P : Finset (Fin n)) (ht : 0<t) (hm : t ≤ #P)
    (x a : ℕ) (i j : Fin n) (hi : i ∈ P) (hj : j ∈ P)
    (hij : position P i ≤ position P j) :
    #((range a).filter fun b => j ∈ slab P t x b) ≤
      #((range a).filter fun b => i ∈ slab P t x b) := by
  rw [prefix_size P ht hm x a j hj,prefix_size P ht hm x a i hi]
  apply card_le_card
  intro v hv
  obtain ⟨h1,h2⟩ := mem_filter.mp hv
  exact mem_filter.mpr ⟨h1,lt_of_le_of_lt
    (Nat.div_le_div_right (Nat.add_le_add_left hij _)) h2⟩

end SymCost
