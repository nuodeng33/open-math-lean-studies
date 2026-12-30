import KSFinalSExchange

namespace KSFinal
noncomputable section
namespace Signal
open Forms


variable {I N : Type} [Fintype N] [DecidableEq N]
   (F : Family ℚ I (Square ℚ N)) (C : (Square ℚ N)ˣ)
   (hc : C.val.transpose = -C.val)
   (hf : ∀ i, (adjoint C hc).ρ (F.E i) = F.E i)
local instance : Invertible (2:ℚ) := invertibleOfNonzero (by norm_num)

variable [DecidableEq I] [Fintype I] (hd : Fintype.card I = 9) (hn : Fintype.card N = 32)
include hf hd hn

theorem same_weight {j : I} {s t : Finset I} (hs : active j s)
    (ht : j∈t) (hst : t.card=s.card)
    {M : Module.End ℚ (Square ℚ N)} (hm : M∈equivariant F j)
    {a : ℚ} (he : M (F.word s).val=a • (F.word s).val) :
    M (F.word t).val=a • (F.word t).val := by
  refine propagate j (fun r => M (F.word r).val=a • (F.word r).val) s t hs.1 ht hst he ?_
  intro u hu hcard hp i k hi hk hj
  let v := insert k (u.erase i)
  have hv : active j v := by
    refine ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hj.symm,hu⟩),?_⟩
    unfold v
    rw [exchange_card u i k hi hk,hcard]
    exact hs.2
  have hki : k≠j := fun h => hk (h.symm ▸ hu)
  have hik : i≠k := fun h => hk (h ▸ hi)
  obtain ⟨ha,hb⟩ := rotate_sign F i k u hi hk _ (signs_word F u (by rw [hcard];exact parity hs))
  have hrot := rotate F hm i k hj hki hik _ a hp ha
  let J := adjoint C hc
  have hu' : active j u := ⟨hu,by rw [hcard];exact hs.2⟩
  have he' : J.ρ (F.E i*F.E k*(F.word u).val)=F.E i*F.E k*(F.word u).val := by
    rw [J.reverse,J.reverse,hf,hf,symmetric_word F C hc hf hu',F.anti k i hik.symm,mul_neg,ha]
  obtain ⟨b,hb'⟩ := single_line F C hc hf hd hn hv _ hb he'
  have hb0 : b≠0 := by
    have : Nonempty N := Fintype.card_pos_iff.mp (by omega)
    intro h
    rw [h,zero_smul] at hb'
    exact (((F.isUnit i).mul (F.isUnit k)).mul (F.word u).isUnit).ne_zero hb'
  rw [hb',map_smul,smul_comm a b] at hrot
  exact smul_right_injective _ hb0 hrot

theorem eigenspace {j : I} {s t : Finset I} (hs : active j s)
    (ht : j∈t) (hst : t.card=s.card)
    {M : Module.End ℚ (Square ℚ N)} (hm : M∈equivariant F j)
    {a : ℚ} (he : M (F.word s).val=a • (F.word s).val)
    (x : Square ℚ N) (hx : F.signs t x) (hy : (adjoint C hc).ρ x=x) :
    M x=a • x := by
  have ht' : active j t := ⟨ht,by rw [hst];exact hs.2⟩
  obtain ⟨b,rfl⟩ := single_line F C hc hf hd hn ht' x hx hy
  rw [map_smul,same_weight F C hc hf hd hn hs ht hst hm he,smul_comm b a]

theorem two_modes (B : TraceFrame F.Z (tr ℚ N) 4) (j : I)
    (M : Module.End ℚ (Square ℚ N)) (hm : M∈equivariant F j) :
    ∃ u v : ℚ, ∀ s, active j s → ∀ x, F.signs s x → (adjoint C hc).ρ x=x →
      (reduce F C hc B j*M*reduce F C hc B j) x=(if s.card=8 then v else u) • x := by
  obtain ⟨s,t,hs,ht,hj,hst⟩ := Family.four_pair hd j
  have hs' : active j s := ⟨hj,Or.inl hs⟩
  have ht' : active j (s∪t) := ⟨Finset.mem_union_left _ hj,Or.inr (by
    rw [Finset.card_union_of_disjoint hst,hs,ht])⟩
  obtain ⟨u,hu⟩ := eigen_word F C hc hf B hd hn hs' hm
  obtain ⟨v,hv⟩ := eigen_word F C hc hf B hd hn ht' hm
  have hr := background_equivariant F C hc hf j (reduce_mem F C hc B j)
  have hh := (equivariant F j).mul_mem ((equivariant F j).mul_mem hr hm) hr
  refine ⟨u,v,?_⟩
  intro r h
  split
  · rename_i hr'
    exact eigenspace F C hc hf hd hn ht' h.1
      (by rw [Finset.card_union_of_disjoint hst,hs,ht,hr']) hh hv
  · rename_i hr'
    exact eigenspace F C hc hf hd hn hs' h.1 ((h.2.resolve_right hr').trans hs.symm) hh hu

end Signal
end
end KSFinal
