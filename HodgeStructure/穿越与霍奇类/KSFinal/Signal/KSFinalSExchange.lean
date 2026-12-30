import KSFinalSScalar

namespace KSFinal
noncomputable section
namespace Signal
open Forms


variable {I N : Type} [Fintype N] [DecidableEq N]
   (F : Family ℚ I (Square ℚ N)) (C : (Square ℚ N)ˣ)
   (hc : C.val.transpose = -C.val)
   (hf : ∀ i, (adjoint C hc).ρ (F.E i) = F.E i)
local instance : Invertible (2:ℚ) := invertibleOfNonzero (by norm_num)

variable [DecidableEq I]

theorem exchange_card (s : Finset I) (i k : I) (hi : i∈s) (hk : k∉s) :
    (insert k (s.erase i)).card=s.card := by
  rw [Finset.card_insert_of_notMem (fun h => hk (Finset.mem_of_mem_erase h)),
    Finset.card_erase_add_one hi]

theorem propagate (j : I) (P : Finset I → Prop) (s t : Finset I)
    (hs : j∈s) (ht : j∈t) (hst : t.card=s.card) (ha : P s)
    (step : ∀ u, j∈u → u.card=s.card → P u →
      ∀ i k, i∈u → k∉u → i≠j → P (insert k (u.erase i))) : P t := by
  have base (u : Finset I) (hc : u.card=s.card) (hu : u⊆t) (hp : P u) : P t := by
    rw [Finset.eq_of_subset_of_card_le hu (hst.trans hc.symm).le] at hp
    exact hp
  have aux (n : ℕ) : ∀ u, j∈u → u.card=s.card → P u → (u \ t).card ≤ n → P t := by
    induction n with
    | zero =>
      intro u _ hc hp hh
      apply base u hc _ hp
      by_contra hn
      have hm := Finset.card_pos.mpr (Finset.sdiff_nonempty.mpr hn)
      omega
    | succ n ih =>
      intro u hu hc hp hh
      by_cases hn : u⊆t
      · exact base u hc hn hp
      have hr : ¬ t⊆u := by
        intro h
        exact hn (Finset.eq_of_subset_of_card_le h (hc.trans hst.symm).le).symm.subset
      obtain ⟨i,hi⟩ := Finset.sdiff_nonempty.mpr hn
      obtain ⟨k,hk⟩ := Finset.sdiff_nonempty.mpr hr
      obtain ⟨hia,hib⟩ := Finset.mem_sdiff.mp hi
      obtain ⟨hka,hkb⟩ := Finset.mem_sdiff.mp hk
      have hj : i≠j := fun he => hib (he.symm ▸ ht)
      refine ih (insert k (u.erase i)) (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hj.symm,hu⟩))
        ((exchange_card u i k hia hkb).trans hc) (step u hu hc hp i k hia hkb hj) ?_
      have he : insert k (u.erase i) \ t = (u \ t).erase i := by
        ext l
        by_cases h : l=k
        · subst l;simp [hka]
        simp [h,and_assoc]
      rw [he]
      have he' := Finset.card_erase_add_one hi
      omega
  exact aux _ s hs rfl ha le_rfl

omit [DecidableEq I] in
theorem rotate {j : I} {M : Module.End ℚ (Square ℚ N)} (hm : M∈equivariant F j)
    (i k : I) (hi : i≠j) (hk : k≠j) (hik : i≠k)
    (x : Square ℚ N) (a : ℚ) (he : M x=a • x)
    (hx : F.E i*F.E k*x=-(x*(F.E i*F.E k))) :
    M (F.E i*F.E k*x)=a • (F.E i*F.E k*x) := by
  have ht := hm i hi k hk hik x
  have hy : x*(F.E i*F.E k)=-(F.E i*F.E k*x) := by rw [hx,neg_neg]
  rw [he,mul_smul_comm,smul_mul_assoc,← smul_sub,hy,sub_neg_eq_add,map_add,
    smul_add] at ht
  rw [← two_smul ℚ, ← two_smul ℚ] at ht
  exact smul_right_injective _ (by norm_num : (2:ℚ)≠0) ht

theorem rotate_sign (i k : I) (s : Finset I) (hi : i∈s) (hk : k∉s)
    (x : Square ℚ N) (hx : F.signs s x) :
    F.E i*F.E k*x=-(x*(F.E i*F.E k)) ∧
      F.signs (insert k (s.erase i)) (F.E i*F.E k*x) := by
  have ne : i≠k := fun h => hk (h ▸ hi)
  constructor
  · rw [mul_assoc,← F.shift k x,hx k,ite_eq_right hk,← mul_assoc,
      ← F.shift i x,hx i,ite_eq_left hi,neg_mul,neg_mul,mul_assoc]
  intro l
  rw [F.τ_mul,F.τ_mul,F.τ_letter,F.τ_letter,hx]
  by_cases h : l=i
  · subst l;simp [hi,ne]
  by_cases t : l=k
  · subst l;simp [hk,ne.symm]
  by_cases hl : l∈s <;> simp [h,t,hl]

end Signal
end
end KSFinal
