import SymCostFill

namespace SymCost

open Finset

variable {n t b x y r q p k A B : ℕ} {P : Finset (Fin n)}

theorem sign_bin (P : Finset (Fin n)) : Binary (vector P) := by
  intro i
  unfold vector
  split <;> simp

theorem sign_perm (P : Finset (Fin n)) (σ : Equiv.Perm (Fin n)) :
    vector P ∘ σ = vector (P.map σ.symm.toEmbedding) := by
  funext i
  simp [vector]

theorem elementary (h : #P ≤ t) (hh : 2*t ≤ n) (hw : n.choose t ≤ b) :
    WeylRow b (vector P) := by
  let S := ((univ : Finset (Fin n)).powersetCard (#P)).image vector
  let L := S ∪ S.image Neg.neg
  have hg (σ : Equiv.Perm (Fin n)) : vector P ∘ σ ∈ S := by
    rw [sign_perm]
    exact mem_image.mpr ⟨_,mem_powersetCard.mpr ⟨subset_univ _,card_map _⟩,rfl⟩
  have hs : #S ≤ b := by
    refine card_image_le.trans ?_
    rw [card_powersetCard,card_univ,Fintype.card_fin]
    exact (choose_step h (by omega)).trans hw
  have hN : #(S.image Neg.neg) ≤ b := card_image_le.trans hs
  exact ⟨sign_bin _,L,⟨fun σ => mem_union_left _ (hg σ),
    fun σ => mem_union_right _ (mem_image.mpr ⟨_,hg σ,rfl⟩)⟩,
    (card_union_le _ _).trans (by omega)⟩

theorem flip_row {x : Vec n} (h : WeylRow b x) : WeylRow b (-x) := by
  obtain ⟨hb,S,hs,hc⟩ := h
  refine ⟨?_,S,⟨hs.2,by rw [neg_neg];exact hs.1⟩,hc⟩
  intro i
  rcases hb i with e|e <;> simp [e]

def Plan (P : Finset (Fin n)) (t x p : ℕ) (D : ℕ → Finset (Fin n)) : Prop :=
  (∀ i, #(univ.filter fun a : Fin p => i ∈ D a) = if i ∈ P then x else 0) ∧
  (∀ a, #(D a) ≤ t) ∧
  (∀ (i j : Fin n), i ∈ P → j ∈ P → position P i ≤ position P j →
    ∀ a, #((range a).filter fun v => j ∈ D v) ≤ #((range a).filter fun v => i ∈ D v))

theorem plan (P : Finset (Fin n)) (ht : 0<t) (hh : t ≤ #P) (hx : #P*x ≤ t*p) :
    Plan P t x p (slab P t x) :=
  ⟨slot_count P ht hh hx,slot_capacity P ht x,
    fun i j hi hj hij a => prefix_partition P ht hh x a i j hi hj hij⟩

theorem plan_mass {D : ℕ → Finset (Fin n)} (h : Plan P t x p D) (i : Fin n) :
    ∑ a : Fin p, vector (D a) i = 2*(if i ∈ P then (x : ℚ) else 0) - p := by
  let f : Fin p → Vec n := fun a => vector (D a)
  have hu := mass_eq univ f (fun a _ => sign_bin (D a)) i
  have ho : occurrences univ f i 1 = if i ∈ P then x else 0 := by
    rw [← h.1 i]
    unfold occurrences
    congr 1
    ext a
    by_cases hi : i ∈ D a.val <;> norm_num [f,vector,hi]
  rw [ho,card_univ,Fintype.card_fin] at hu
  unfold mass at hu
  simpa using hu

theorem plan_supply {D F : ℕ → Finset (Fin n)} (hD : Plan P t x (x+q) D)
    (hF : Plan Pᶜ t y (y+q) F) (hh : 2*t ≤ n) (hw : n.choose t ≤ b)
    (he : x+y=r) (hk : r+2*q ≤ k) : WeylWitness P b r k := by
  let f : Fin (x+q) ⊕ Fin (y+q) → Vec n :=
    Sum.elim (fun i => vector (D i)) (fun i => -vector (F i))
  let g := f ∘ finSumFinEquiv.symm
  refine ⟨(x+q)+(y+q),g,by omega,?_,?_⟩
  · intro a
    unfold g
    rw [Function.comp_apply]
    cases finSumFinEquiv.symm a with
    | inl i => exact elementary (hD.2.1 i) hh hw
    | inr i => exact flip_row (elementary (hF.2.1 i) hh hw)
  · intro i
    unfold mass
    rw [← Equiv.sum_comp finSumFinEquiv (fun a => g a i), Fintype.sum_sum_type]
    simp only [g,f,Function.comp_apply,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr,
      Pi.neg_apply,sum_neg_distrib]
    rw [plan_mass hD,plan_mass hF,← he]
    by_cases h : i ∈ P <;> simp [h] <;> ring

theorem build_weyl (ha : #P=A+t) (hb : #Pᶜ=B+t) (hA : 0<A) (hB : 0<B)
    (ht : 0<t) (hw : n.choose t ≤ b)
    (hc : RectCap.balance A B t r q) (hk : r+2*q ≤ k) : WeylWitness P b r k := by
  obtain ⟨p,g,he,hp,hg,_⟩ := RectCap.pack hA hB hc
  rw [← ha] at hp
  rw [← hb] at hg
  have h := hb
  rw [card_compl,Fintype.card_fin] at h
  exact plan_supply (plan P ht (by omega) hp) (plan Pᶜ ht (by omega) hg)
    (by omega) hw he hk

theorem exact_weyl (ha : #P=A+t) (hb : #Pᶜ=B+t) (hA : 0<A) (hB : 0<B)
    (ht : 0<t) (hw : n.choose t ≤ b) (hT : Threshold n t b) :
    WeylWitness P b r k ↔ ∃ q, RectCap.balance A B t r q ∧ r+2*q ≤ k := by
  refine ⟨to_boxes hT ha hb hA hB,?_⟩
  rintro ⟨q,hq,hk⟩
  exact build_weyl ha hb hA hB ht hw hq hk

end SymCost
