import NormFibre

namespace NormTensor

open Finset
noncomputable section

variable {k n : ℕ} {R : Type*} [CommRing R]

variable {r : ℕ}

def Grid (x : Word k n) (e : Fin k ≃ Fin r × Fin n) : Prop :=
    ∀ p, (e p).1.val = col x p ∧ (e p).2 = x p

def row (e : Fin k ≃ Fin r × Fin n) (y : Word k n) (a : Fin r) : Word n n :=
    fun j => y (e.symm (a,j))

def copies (v : Coeff n n R) (e : Fin k ≃ Fin r × Fin n) : Coeff k n R :=
    fun y => ∏ a, v (row e y a)

theorem row_perm {x y : Word k n} {e : Fin k ≃ Fin r × Fin n} (he : Grid x e)
    {σ : Equiv.Perm (Fin k)} (h : Match x y σ) (a : Fin r) :
    Function.Bijective (row e y a) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,rfl⟩
  intro i j eq
  have hc : col x (e.symm (a,i)) = col x (e.symm (a,j)) := by
    rw [←(he _).1, ←(he (e.symm (a,j))).1]
    simp
  have hf := match_injective h hc eq
  exact congrArg Prod.snd (e.symm.injective hf)

theorem aligned {x y : Word k n} {e : Fin k ≃ Fin r × Fin n} (he : Grid x e)
    (σ : Fin r → Equiv.Perm (Fin n)) (h : ∀ a j, σ a j = row e y a j) :
    Match x y ((e.trans (Equiv.prodCongrRight σ)).trans e.symm) := by
  intro p
  obtain ⟨a,j,eq⟩ : ∃ a j, e p = (a,j) := ⟨(e p).1,(e p).2,rfl⟩
  simp only [Equiv.trans_apply,eq,Equiv.prodCongrRight_apply]
  constructor
  · rw [←(he _).1,←(he p).1,eq]
    simp
  · rw [←(he _).2, Equiv.apply_symm_apply]
    change σ a j = y p
    rw [h, row, ←eq, Equiv.symm_apply_apply]

theorem grid_product {x y : Word k n} {e : Fin k ≃ Fin r × Fin n}
    (he : Grid x e) :
    (block x y : R) = copies (block (id : Word n n)) e y := by
  by_cases h : ∃ σ, Match x y σ
  · obtain ⟨σ,hm⟩ := h
    let τ := fun a => Equiv.ofBijective (row e y a) (row_perm he hm a)
    have hmatch := aligned (y := y) he τ (fun _ _ => rfl)
    rw [block_of_match hmatch, Equiv.Perm.sign_trans_trans_symm,
      Equiv.Perm.sign_prodCongrRight,Units.coe_prod,Int.cast_prod]
    apply prod_congr rfl
    intro a _
    exact (block_of_match (σ := τ a) (x := id) (y := row e y a)
      (fun p => ⟨(unit_col identity_balanced (τ a p)).trans
        (unit_col identity_balanced p).symm,rfl⟩)).symm
  · have hn : (block x y : R) = 0 := by
      by_contra hz
      exact h (match_of_ne hz)
    rw [hn]
    by_contra bad
    apply h
    have hr (a : Fin r) : ∃ σ, Match (id : Word n n) (row e y a) σ := by
      apply match_of_ne (R := R)
      intro hz
      exact bad (prod_eq_zero (mem_univ a) hz).symm
    choose σ hs using hr
    exact ⟨_, aligned he σ (fun a j => (hs a j).2)⟩

variable [IsDomain R] [CharZero R]

theorem repeat_first {v : Coeff n n R} (h : KilledAll v) (hn : v id = 1)
    {x : Word k n} {e : Fin k ≃ Fin r × Fin n} (he : Grid x e) :
    copies v e = block x := by
  have eq : v = block (id : Word n n) := funext (fun y => by
    rw [first_alternating h,hn,one_mul])
  rw [eq]
  exact funext (fun _ => (grid_product he).symm)

variable {T : Type*} [CommMonoid T]

theorem realize (hn : 0 < n) {G : Fin n → Fin n → Prop}
    (hc : ∀ i j, Chain G i j) (noLoop : ∀ i, ¬G i i)
    {z : Fin n → T} {u : T} {v : Coeff n n R}
    (edge : ∀ i j, G i j → Killed v i j) (unit : v id = 1)
    (P : Coeff k n R → Prop)
    (zero : P 0)
    (combine : ∀ (a : R) w t, P w → P t → P (fun y => a * w y + t y))
    (power : ∀ r (e : Fin k ≃ Fin r × Fin n), (∏ i, z i) ^ r = u → P (copies v e))
    {c : Coeff k n R} (h : Detects G z u c) : P c := by
  obtain ⟨w,⟨⟨hw,hs⟩,rfl⟩,_⟩ := (fibre_exact hn hc noLoop z u c).mp h
  rcases hs with hz|⟨r,hk,hu⟩
  · rw [hz,synth_zero]
    exact zero
  have any (x) (hx : w x ≠ 0) : P (block x) := by
    let i : Fin n := ⟨0,hn⟩
    have hb := (hw x hx).1
    obtain ⟨e,he⟩ := block_grid hb i
    have eq : (occ x i).card = r :=
      Nat.eq_of_mul_eq_mul_left hn ((rect_size hb i).symm.trans hk)
    rw [←repeat_first (spread hc edge) unit (show Grid x e from he)]
    exact power _ e (by rw [eq,hu])
  have sums (s : Finset (Word k n)) : P (fun y => ∑ x ∈ s, w x * block x y) := by
    induction s using Finset.induction_on with
    | empty =>
        simpa only [sum_empty] using (show P (fun _ => 0) from zero)
    | @insert a s ha ih =>
        simp only [sum_insert ha]
        by_cases h0 : w a = 0
        · simpa [h0] using ih
        exact combine (w a) (block a) _ (any a h0) ih
  exact sums univ

end
end NormTensor
