import NormSpan
import Mathlib.Order.Preorder.Finite

namespace NormTensor

open Finset
noncomputable section

variable {k n : ℕ} {R : Type*} [CommRing R]

variable {T : Type*} [CommMonoid T]

def Detects (G : Fin n → Fin n → Prop) (z : Fin n → T) (u : T)
    (c : Coeff k n R) : Prop :=
  (∀ i j, G i j → ∀ y, (∑ p ∈ occ y i, c (Function.update y p j)) = 0) ∧
  (∀ x, c x ≠ 0 → (∏ p, z (x p)) = u)

def Allowed (z : Fin n → T) (u : T) (w : Coeff k n R) : Prop :=
  Supported w ∧ (w = 0 ∨ ∃ r : ℕ, k = n * r ∧ (∏ i, z i) ^ r = u)

theorem phase {x : Word k n} (h : Balanced x) (z : Fin n → T) (i : Fin n) :
    (∏ p, z (x p)) = (∏ j, z j) ^ (occ x i).card := by
  rw [←prod_fiberwise univ x (fun p => z (x p)), ←prod_pow]
  refine prod_congr rfl fun j _ => ?_
  calc
    _ = ∏ _p ∈ occ x j, z j := by
      apply prod_congr rfl
      intro p hp
      rw [mem_occ.mp hp]
    _ = _ := by rw [prod_const, h j i]

theorem synth_zero : synth (0 : Coeff k n R) = 0 := by
  funext x
  simp [synth]

theorem block_grid {x : Word k n} (h : Balanced x) (i : Fin n) :
    ∃ e : Fin k ≃ Fin (occ x i).card × Fin n, ∀ p,
      (e p).1.val = col x p ∧ (e p).2 = x p := by
  have bound (p : Fin k) : col x p < (occ x i).card := by
    rw [h i (x p)]
    exact before_lt (mem_occ.mpr rfl)
  let f := fun p : Fin k => ((⟨col x p,bound p⟩ : Fin (occ x i).card),x p)
  have hi : Function.Injective f := by
    intro p q eq
    exact col_injective x (congrArg (fun y => y.1.val) eq) (congrArg Prod.snd eq)
  have hb : Function.Bijective f := by
    apply (Fintype.bijective_iff_injective_and_card f).mpr
    refine ⟨hi,?_⟩
    simpa [Fintype.card_prod,Nat.mul_comm] using rect_size h i
  exact ⟨Equiv.ofBijective f hb,fun _ => ⟨rfl,rfl⟩⟩

theorem unit_col {x : Word n n} (b : Balanced x) (p : Fin n) : col x p = 0 := by
  have h : (occ x (x p)).card = 1 := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero
    (by intro z; have t := p.isLt; omega)) ((rect_size b (x p)).symm.trans (Nat.mul_one n).symm)
  have hl : col x p < (occ x (x p)).card := before_lt (mem_occ.mpr rfl)
  omega

theorem unit_tableau {x : Word n n} (t : Tableau x) : x = id := by
  have h : StrictMono x := by
    intro p q lt
    have eq : col x p = col x q := (unit_col t.1 p).trans (unit_col t.1 q).symm
    rcases lt_trichotomy (x p) (x q) with a|a|a
    · exact a
    · exact (lt.ne (col_injective x eq a)).elim
    · exact (lt.not_ge (col_order t.2 eq a).le).elim
  exact StrictMono.eq_id h

theorem identity_balanced : Balanced (id : Word n n) := by
  intro i j
  have h (l : Fin n) : occ (id : Word n n) l = {l} := by
    ext p
    simp
  rw [h i,h j,card_singleton,card_singleton]

variable [IsDomain R] [CharZero R]

theorem fibre_exact (hn : 0 < n) {G : Fin n → Fin n → Prop}
    (hc : ∀ i j, Chain G i j) (noLoop : ∀ i, ¬G i i)
    (z : Fin n → T) (u : T) (c : Coeff k n R) :
    Detects G z u c ↔ ∃! w, Allowed z u w ∧ synth w = c := by
  let i : Fin n := ⟨0,hn⟩
  constructor
  · rintro ⟨hedge,hs⟩
    have e : ∀ a b, G a b → Killed c a b := by
      intro a b hab x
      rw [move_eval,hedge a b hab x]
    obtain ⟨w,hw,un⟩ := (edge_exact hc noLoop c).mp e
    have al : Allowed z u w := by
      refine ⟨hw.1,?_⟩
      by_cases h : c = 0
      · left
        exact synth_injective hw.1 (fun _ h0 => (h0 rfl).elim)
          (hw.2.trans (h.trans synth_zero.symm))
      obtain ⟨x,hx⟩ := exists_lowest h
      have b := balanced (spread hc e) hx.1
      exact Or.inr ⟨_,rect_size b i,(phase b z i).symm.trans (hs x hx.1)⟩
    exact ⟨w,⟨al,hw.2⟩, fun y hy => un y ⟨hy.1.1,hy.2⟩⟩
  · rintro ⟨w,⟨⟨hw,hz⟩,rfl⟩,_⟩
    constructor
    · intro a b hab x
      rw [←move_eval]
      exact synth_killed hw a b (fun eq => noLoop a (eq.symm ▸ hab)) x
    · intro x hx
      rcases hz with eq|⟨r,hk,hu⟩
      · exact (hx (by rw [eq,synth_zero]; rfl)).elim
      have b := balanced (synth_killed hw) hx
      have eq : (occ x i).card = r :=
        Nat.eq_of_mul_eq_mul_left hn ((rect_size b i).symm.trans hk)
      rw [phase b z i,eq,hu]

theorem first_alternating {c : Coeff n n R} (e : KilledAll c) (y : Word n n) :
    c y = c id * block (id : Word n n) y := by
  obtain ⟨w,hw,rfl⟩ := produce e
  have h (v : Word n n) : synth w v = w id * block (id : Word n n) v := by
    unfold synth
    rw [sum_eq_single (id : Word n n)]
    · intro a _ ha
      have eq : w a = 0 := by
        by_contra nz
        exact ha (unit_tableau (hw a nz))
      rw [eq,zero_mul]
    · simp
  rw [h y,h id,block_diag,mul_one]

theorem first_sign {G : Fin n → Fin n → Prop}
    (hc : ∀ i j, Chain G i j) {c : Coeff n n R}
    (he : ∀ i j, G i j → Killed c i j) (σ : Equiv.Perm (Fin n)) :
    c σ = c id * ((Equiv.Perm.sign σ : ℤ) : R) := by
  have h : Match (id : Word n n) σ σ := fun p =>
    ⟨(unit_col identity_balanced (σ p)).trans (unit_col identity_balanced p).symm,rfl⟩
  rw [first_alternating (spread hc he),block_of_match h]

end
end NormTensor
