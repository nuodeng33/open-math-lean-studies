import SymCostRound

namespace SymCost
open Finset

variable {n b A B r s k : ℕ} {P : Finset (Fin n)}

def Price (A B r s k : ℕ) : Prop :=
  ∃ p q : ℕ, p + q + s = r ∧ r + 2*A*p ≤ k ∧ r + 2*B*q ≤ k

def Supplies (b : ℕ) (P : Finset (Fin n)) (r s k : ℕ) : Prop :=
  ∃ lo hi : List (Vec n), (∀ x ∈ lo, Light b x) ∧ (∀ x ∈ hi, Bounded x) ∧
    hi.length ≤ s ∧ lo.length + hi.length ≤ k ∧
    ∀ i, cost lo i + cost hi i = if i ∈ P then (r : ℚ) else -(r : ℚ)

theorem price_lower {t u : ℕ} (hs : s ≤ r) (ht : t ≤ s) (hk : u+t ≤ k)
    (h : Fits A B (r-t) u) : Price A B r s k := by
  obtain ⟨p,q,hpq,hp,hq⟩ := h
  let x := min p (r-s)
  let y := r-s-x
  have xle : x ≤ p := min_le_left _ _
  have yle : y ≤ q := by unfold y x;omega
  have e : x+y+s=r := by unfold y x;omega
  exact ⟨x,y,e,by have := Nat.mul_le_mul_left (2*A) xle;omega,
    by have := Nat.mul_le_mul_left (2*B) yle;omega⟩

theorem necessary (hc : 2*b < cut n) (hn : 2 ≤ n) (hs : s ≤ r)
    (hA : #P = A+1) (hB : #Pᶜ = B+1) (h : Supplies b P r s k) : Price A B r s k := by
  obtain ⟨lo,hi,hl,hh,ht,hk,he⟩ := h
  apply price_lower hs ht hk
  have hget (t : Fin lo.length) := hl _ (lo.get_mem t)
  choose z a hza using fun t => baseline hc hn _ (hget t)
  rw [← Fintype.card_fin lo.length, ← card_univ]
  refine low_counts univ P hA hB lo.get z a
    (fun t _ => (hget t).1) (fun t _ => (hza t).2.2) (fun t _ => ⟨(hza t).1,(hza t).2.1⟩) ?_ ?_
  · intro i hiP
    have h₁ := score_limits hi hh i
    have h₂ := he i
    rw [ite_eq_left hiP] at h₂
    rw [← cost_entries, Nat.cast_sub (ht.trans hs)]
    linarith
  · intro i hiP
    have h₁ := score_limits hi hh i
    have h₂ := he i
    rw [ite_eq_right (mem_compl.mp hiP)] at h₂
    rw [sum_neg_distrib,← cost_entries,Nat.cast_sub (ht.trans hs)]
    linarith

def peak (i : Fin n) : Vec n := fun j => (if j = i then 2 else 0) - 1

theorem light_neg {v : Vec n} (hs : Light b v) : Light b (-v) := by
  obtain ⟨hb,S,hw,hs⟩ := hs
  refine ⟨?_,S,⟨hw.2, by rw [neg_neg];exact hw.1⟩,hs⟩
  intro i
  simp only [Pi.neg_apply]
  constructor <;> linarith [(hb i).1,(hb i).2]

theorem light_peak (hn : n ≤ b) (i : Fin n) : Light b (peak i) := by
  let D := (univ : Finset (Fin n)).image peak
  let S := D ∪ D.image Neg.neg
  have perm (σ : Equiv.Perm (Fin n)) : peak i ∘ σ ∈ D := by
    refine mem_image.mpr ⟨σ.symm i,mem_univ _,?_⟩
    funext j
    simp [peak,Equiv.eq_symm_apply]
  refine ⟨?_, S,⟨fun σ => mem_union_left _ (perm σ),
    fun σ => mem_union_right _ (mem_image.mpr ⟨_,perm σ,rfl⟩)⟩,?_⟩
  · intro j
    unfold peak
    split <;> norm_num
  · have hD : #D ≤ n := by
      unfold D
      exact card_image_le.trans (by simp)
    have hN : #(D.image Neg.neg) ≤ #D := card_image_le
    exact (card_union_le _ _).trans (by omega)

theorem light_one (hn : 0 < b) : Light b (fun _ : Fin n => 1) := by
  let u : Vec n := fun _ => 1
  have h₁ : #({u,-u} : Finset (Vec n)) ≤ 2 := by
    exact (card_insert_le _ _).trans (by simp)
  refine ⟨fun _ => by norm_num, {u,-u}, ⟨fun _ => mem_insert_self _ _,fun _ => ?_⟩,
    h₁.trans (by omega)⟩
  exact mem_insert_of_mem (mem_singleton_self _)

end SymCost
