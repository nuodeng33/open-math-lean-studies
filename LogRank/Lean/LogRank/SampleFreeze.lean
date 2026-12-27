module

public import LogRank.BatchMenu
public import LogRank.GreedyRigidity
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod

/-!
Finite counting with ordered samples. Fix a discrete description, then
condition on positions disjoint from the ones still used for testing.
No independence is asserted after an adaptive choice of positions.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace LogRank.Sample

open Finset
variable {X Y Z : Type} {r n k C : ℕ}

/-- A single value of a finite description works on a large part of S. -/
theorem fix_code [Fintype Z] (S : Finset X) (hs : S.Nonempty) (P : Z → X → Prop)
    (h : ∀ x ∈ S, ∃ z, P z x) :
    ∃ z, ∃ T ⊆ S, S.card ≤ Fintype.card Z * T.card ∧ ∀ x ∈ T, P z x := by
  classical
  obtain ⟨x₀,hx₀⟩ := hs
  obtain ⟨z₀,_⟩ := h _ hx₀
  let _ : Nonempty Z := ⟨z₀⟩
  let g (x : X) := if hx : x ∈ S then (h x hx).choose else z₀
  obtain ⟨z,hz⟩ := Sparse.large_class S g
  refine ⟨z,_,filter_subset _ _,hz,?_⟩
  intro x hx
  obtain ⟨hx,hxz⟩ := mem_filter.mp hx
  rw [← hxz]
  simp only [g,dite_eq_left hx]
  exact (h x hx).choose_spec

theorem card_emb_le (n r : ℕ) : Fintype.card (Fin n ↪ Fin r) ≤ r^n := by
  apply (Fintype.card_le_of_injective (fun e : Fin n ↪ Fin r => (e : Fin n → Fin r))
    (fun _ _ h => Function.Embedding.ext (congrFun h))).trans
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]

variable [Fintype X] [Nonempty X]

/-- Fix coordinates outside the embedding. All retained histories share
one training assignment, while the test positions can vary. -/
theorem leave_free (e : Fin n ↪ Fin r) (S : Finset ((Fin r → X) × Y))
    (hs : Fintype.card X^r * k ≤ C*S.card) :
    ∃ (x : Fin r → X) (T : Finset ((Fin n → X) × Y)),
      Fintype.card X^n * k ≤ C*T.card ∧
      ∀ v ∈ T, ∃ a, (a,v.2) ∈ S ∧ a ∘ e = v.1 ∧ ∀ i ∉ Set.range e, a i = x i := by
  classical
  let W := (Set.range e)ᶜ
  let g (v : (Fin r → X) × Y) (i : W) := v.1 i
  let l (v : (Fin r → X) × Y) := (v.1 ∘ e, v.2)
  obtain ⟨b,hb⟩ := Sparse.large_class S g
  let B := S.filter fun a => g a = b
  have hu : Set.InjOn l ↑B := by
    intro z hz v hv he
    have h1 : z.1 ∘ e = v.1 ∘ e := congrArg Prod.fst he
    have h2 : g z = g v := (mem_filter.mp hz).2.trans (mem_filter.mp hv).2.symm
    have he' : (l z).2 = (l v).2 := congrArg Prod.snd he
    refine Prod.ext (funext fun i => ?_) he'
    by_cases hi : i ∈ Set.range e
    · obtain ⟨j,rfl⟩ := hi
      exact congrFun h1 j
    exact congrFun h2 ⟨i,hi⟩
  let x (i : Fin r) : X := if hi : i ∈ W then b ⟨i,hi⟩ else Classical.arbitrary X
  refine ⟨x,B.image l,?_,?_⟩
  · rw [card_image_of_injOn hu]
    have hr : n ≤ r := by simpa using Fintype.card_le_of_injective e e.injective
    have hc : Fintype.card (W → X) = Fintype.card X ^ (r-n) := by
      rw [Fintype.card_fun]
      have hW : Fintype.card W = r-n := by
        unfold W
        rw [Fintype.card_compl_set,Set.card_range_of_injective e.injective,
          Fintype.card_fin,Fintype.card_fin]
      rw [hW]
    rw [hc] at hb
    apply Nat.le_of_mul_le_mul_left _ (pow_pos (Fintype.card_pos (α := X)) (r-n))
    rw [← mul_assoc,Nat.pow_sub_mul_pow _ hr]
    exact (hs.trans (Nat.mul_le_mul_left C hb)).trans_eq (by unfold B; ac_rfl)
  intro v hv
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
  obtain ⟨ha,hg⟩ := mem_filter.mp ha
  refine ⟨a.1,ha,rfl,fun i hi => ?_⟩
  unfold x
  rw [dite_eq_left (show i ∈ W from hi)]
  exact congrFun hg ⟨i,hi⟩

theorem leave (e : Fin n ↪ Fin r) (S : Finset (Fin r → X))
    (hs : Fintype.card X^r ≤ C*S.card) :
    ∃ (x : Fin r → X) (T : Finset (Fin n → X)),
      Fintype.card X^n ≤ C*T.card ∧
      ∀ v ∈ T, ∃ a ∈ S, a ∘ e = v ∧ ∀ i ∉ Set.range e, a i = x i := by
  classical
  obtain ⟨x,T,hT,ht⟩ := leave_free e (S ×ˢ (univ : Finset Unit)) (k := 1) (C := C)
    (by simpa using hs)
  refine ⟨x,T.image Prod.fst,?_,?_⟩
  · rw [card_image_of_injective _ (fun a b h => Prod.ext h (Subsingleton.elim _ _))]
    simpa using hT
  intro v hv
  obtain ⟨t,ht',rfl⟩ := mem_image.mp hv
  obtain ⟨a,ha,he,hx⟩ := ht t ht'
  exact ⟨a,(mem_product.mp ha).1,he,hx⟩

variable [Fintype Y] [Nonempty Y]

omit [Nonempty X] [Nonempty Y] in
theorem flip_block (S : Finset (X × Y)) (hs : Fintype.card X*Fintype.card Y ≤ C*S.card) :
    ∃ T : Finset (Y × X), Fintype.card Y*Fintype.card X ≤ C*T.card ∧
      ∀ a ∈ T, (a.2,a.1) ∈ S := by
  classical
  refine ⟨S.image Prod.swap,?_,?_⟩
  · rw [card_image_of_injective _ (show Function.Injective (@Prod.swap X Y) from (Equiv.prodComm X Y).injective),mul_comm]
    exact hs
  intro a ha
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  exact hx

/-- A universal square in every host forces a relatively frequent
square in an ordered sample. Positions in the host are never reused
within a side of a chosen square. -/
theorem host_to_pairs {N : ℕ} (P : (Fin r → X) → (Fin r → Y) → Prop)
    (h : ∀ (a : Fin N → X) (b : Fin N → Y),
      ∃ (e d : Fin r ↪ Fin N), P (a ∘ e) (b ∘ d)) :
    ∃ T : Finset ((Fin r → X) × (Fin r → Y)),
      Fintype.card X^r * Fintype.card Y^r ≤ (N^r*N^r)*T.card ∧
      ∀ v ∈ T, P v.1 v.2 := by
  classical
  let S : Finset ((Fin N → X) × (Fin N → Y)) := univ
  let Z := (Fin r ↪ Fin N) × (Fin r ↪ Fin N)
  let Q (z : Z) (a : (Fin N → X) × (Fin N → Y)) := P (a.1 ∘ z.1) (a.2 ∘ z.2)
  obtain ⟨⟨e,d⟩,U,_,hu,hq⟩ := fix_code S univ_nonempty Q (by
    intro v _
    obtain ⟨e,d,he⟩ := h v.1 v.2
    exact ⟨(e,d),he⟩)
  have hc : Fintype.card Z ≤ N^r*N^r := by
    unfold Z
    rw [Fintype.card_prod]
    exact Nat.mul_le_mul (card_emb_le _ _) (card_emb_le _ _)
  have hc' : Fintype.card X ^ N * Fintype.card Y ^ N ≤ N^r*N^r*U.card := by
    simpa only [S,card_univ,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin] using
      hu.trans (Nat.mul_le_mul_right _ hc)
  obtain ⟨_,A,ha,hA⟩ := leave_free e U hc'
  obtain ⟨B,hb,hB⟩ := flip_block (C := N^r*N^r) A (by simpa using ha)
  obtain ⟨_,D,hd,hD⟩ := leave_free d B (k := Fintype.card X^r) (C := N^r*N^r)
    (by simpa using hb)
  obtain ⟨T,ht,hT⟩ := flip_block (C := N^r*N^r) D (by simpa using hd)
  refine ⟨T,by simpa using ht,?_⟩
  intro v hv
  obtain ⟨b,hb,eb,_⟩ := hD _ (hT _ hv)
  obtain ⟨a,ha,ea,_⟩ := hA _ (hB _ hb)
  have hh : P (a ∘ e) (b ∘ d) := hq _ ha
  rw [ea,eb] at hh
  exact hh

end LogRank.Sample
