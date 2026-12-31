import SymSixBounds

namespace SymCost
open Finset

def High (x : Vec 6) (i : Fin 6) :=
   ∃ z : ℚ, z < x i ∧ ∀ j, j ≠ i → x j = z

def Rise (x : Vec 6) := ∃ i, High x i
def Fall (x : Vec 6) := Rise (-x)

variable {x : Vec 6} {i j : Fin 6} {P : Point 6}

theorem unique_high (hi : High x i) (hj : High x j) : i=j := by
  obtain ⟨u,hu,hi'⟩ := hi
  obtain ⟨v,hv,hj'⟩ := hj
  by_contra e
  linarith only [hu,hv,hi' j (Ne.symm e),hj' i e]

theorem excludes_both (ha : Rise x) (hb : Fall x) : False := by
  obtain ⟨i,u,hu,hi⟩ := ha
  obtain ⟨j,v,hv,hj⟩ := hb
  rw [Pi.neg_apply] at hv
  by_cases e : i=j
  · subst j
    have hex : ∃ k : Fin 6, k≠i := by
      by_cases h : (0:Fin 6)=i
      · exact ⟨1,by rw [← h];decide⟩
      · exact ⟨0,h⟩
    obtain ⟨k,hk⟩ := hex
    have he := hj k hk
    rw [Pi.neg_apply,hi k hk] at he
    linarith
  obtain ⟨k,hki,hkj⟩ := third_site e
  have he := hj k hkj
  have hf := hj i e
  rw [Pi.neg_apply,hi k hki] at he
  rw [Pi.neg_apply] at hf
  linarith

theorem rise_spike (h : Rise x) : Spike x := by
  obtain ⟨i,v,hv,h⟩ := h
  refine ⟨⟨v,i,h⟩,?_⟩
  rintro ⟨u,hu⟩
  by_cases e : (0:Fin 6)=i
  · have h1 := h 1 (by rw [← e];decide)
    linarith only [hu 1,hu i,h1,hv]
  · linarith only [hu 0,hu i,h 0 e,hv]

theorem single_neg (h : Single x) : Single (-x) := by
  obtain ⟨v,i,hv⟩ := h
  exact ⟨-v,i,fun j e => congrArg Neg.neg (hv j e)⟩

theorem spike_sign : Spike x ↔ Rise x ∨ Fall x := by
  constructor
  · rintro ⟨⟨v,i,hi⟩,hn⟩
    rcases lt_trichotomy v (x i) with h|h|h
    · exact Or.inl ⟨i,v,h,hi⟩
    · exact (hn ⟨v,fun j => by by_cases he : j=i;exact he ▸ h.symm;exact hi j he⟩).elim
    · exact Or.inr ⟨i,-v,neg_lt_neg h,fun j e => congrArg Neg.neg (hi j e)⟩
  · rintro (h|h)
    · exact rise_spike h
    · have he := rise_spike h
      refine ⟨by simpa using single_neg he.1,?_⟩
      rintro ⟨u,hu⟩
      exact he.2 ⟨-u,fun j => congrArg Neg.neg (hu j)⟩

theorem single_noncentral (h : Single x) : ¬Central x := by
  obtain ⟨z,i,hi⟩ := h
  rintro ⟨P,hP,hx⟩
  have hp : ∃ j ∈ P, j≠i := by
    by_contra! ht
    have he : P ⊆ {i} := fun j hj => mem_singleton.mpr (ht j hj)
    have hh := card_le_card he
    rw [cloud_iff.mp hP,card_singleton] at hh
    omega
  have hm : ∃ j ∈ Pᶜ, j≠i := by
    by_contra! ht
    have he : Pᶜ ⊆ {i} := fun j hj => mem_singleton.mpr (ht j hj)
    have hh := card_le_card he
    rw [cloud_iff.mp (cloud_flip rfl hP),card_singleton] at hh
    omega
  obtain ⟨p,hp,he⟩ := hp
  obtain ⟨q,hq,hf⟩ := hm
  linarith only [(aligned_sign hx p).1.mp hp,(aligned_sign hx q).2.mp (mem_compl.mp hq),
    hi p he,hi q hf]

theorem aligned_move (σ : Equiv.Perm (Fin 6)) :
    aligned x P ↔ aligned (x ∘ σ) (P.map σ.symm.toEmbedding) := by
  unfold aligned
  rw [← sign_perm]
  exact ⟨fun h i => h (σ i),fun h i => by simpa using h (σ.symm i)⟩

theorem high_move (σ : Equiv.Perm (Fin 6)) :
    High x i ↔ High (x ∘ σ) (σ.symm i) := by
  constructor
  · rintro ⟨z,hz,hs⟩
    refine ⟨z,by simpa using hz,fun j e => hs (σ j) ?_⟩
    exact fun h => e (by rw [← h,Equiv.symm_apply_apply])
  · rintro ⟨z,hz,hs⟩
    exact ⟨z,by simpa using hz,fun j e => by
      simpa using hs (σ.symm j) (fun h => e (σ.symm.injective h))⟩

theorem central_neg (h : Central x) : Central (-x) := by
  obtain ⟨P,hP,hx⟩ := h
  refine ⟨Pᶜ,cloud_flip rfl hP,fun i => ?_⟩
  rw [flip_vector,Pi.neg_apply,Pi.neg_apply,neg_mul_neg]
  exact hx i

theorem central_move (h : Central x) (σ : Equiv.Perm (Fin 6)) : Central (x ∘ σ) := by
  obtain ⟨P,hP,hx⟩ := h
  exact ⟨P.map σ.symm.toEmbedding,by simpa using hP,(aligned_move σ).mp hx⟩

theorem single_move (h : Single x) (σ : Equiv.Perm (Fin 6)) : Single (x ∘ σ) := by
  obtain ⟨v,i,hi⟩ := h
  exact ⟨v,σ.symm i,fun j e =>
    hi (σ j) (fun h => e (by rw [← h,Equiv.symm_apply_apply]))⟩

theorem residual_move (h : Residual x) (σ : Equiv.Perm (Fin 6)) : Residual (x ∘ σ) := by
  have he : (x ∘ σ) ∘ σ.symm = x := by ext;simp
  exact ⟨fun hh => h.1 (he ▸ central_move hh σ.symm),fun hh => h.2 (he ▸ single_move hh σ.symm)⟩

theorem residual_neg (h : Residual x) : Residual (-x) :=
  ⟨fun hh => h.1 (by simpa using central_neg hh),fun hh => h.2 (by simpa using single_neg hh)⟩

end SymCost
