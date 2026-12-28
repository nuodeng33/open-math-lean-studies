module

public import StructureCompetition.BinaryForms.Parity

/-! The cyclic sign variation rule of Sylvester and Reznick for binary forms, counting angular multiplicities. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {b : ℝ} {l : List ℝ} {S : Finset ℝ} {a : ℝ → ℝ} {d n : ℕ}

theorem cyclic_cuts (d : ℕ) (hn : S.Nonempty) (hs : ∀ x∈S, x∈Ioc b (b+π))
    (ha : ∀ x∈S, a x≠0) :
    ∃ l : List ℝ, l.length=variations d S a ∧
      ∀ x∈S, 0<a (S.max' hn)*a x*sineProduct l x := by
  obtain ⟨l,hc,_,hv⟩ := internal_cuts hn hs ha
  rw [variations_eq d a hn]
  split
  · have hu := hs _ (S.min'_mem hn)
    have hl := hs _ (S.max'_mem hn)
    obtain ⟨q,hq,hq'⟩ := exists_between
      (show S.max' hn-π<S.min' hn by linarith only [hu.1,hl.2])
    refine ⟨q::l,by rw [List.length_cons,hc],fun x hx => ?_⟩
    have he := sin_pos_of_pos_of_lt_pi (sub_pos.mpr (hq'.trans_le (S.min'_le _ hx)))
      (by linarith only [hq,S.le_max' _ hx])
    rw [sineProduct_cons,mul_left_comm _ (sin (x-q))]
    exact mul_pos he (hv x hx)
  exact ⟨l,hc,hv⟩

/-- The chart uses representatives in (b,b+π], including the right endpoint.
The count can be witnessed in any other half-turn. -/
theorem sign_variation (h : 1<S.card) (hs : ∀ x∈S, x∈Ioc b (b+π))
    (ha : ∀ x∈S, a x≠0) (hp : mixture d S a≠0)
    (hm : RootMass (traceForm d (mixture d S a)) n) :
    n≤variations d S a := by
  rcases le_total d (variations d S a) with hd|hd
  · exact (hm.degree (mixture_form _ _ _) hp).trans hd
  have hn := Finset.card_pos.mp (by omega : 0<S.card)
  obtain ⟨l,hc,hv⟩ := cyclic_cuts d hn hs ha
  rw [←hc]
  exact hm.test h hs (hc.trans_le hd) (by rw [hc]; exact variation_parity hn hs ha hd) hv

theorem sign_variation_of_order (h : 1<S.card) (hs : ∀ x∈S, x∈Ioc b (b+π))
    (ha : ∀ x∈S, a x≠0) (hp : mixture d S a≠0) {T : Finset ℝ} {w : ℝ → ℕ}
    {c : ℝ} (ht : ∀ t∈T, t∈Ioc c (c+π))
    (ho : ∀ t∈T, Vanishes (traceForm d (mixture d S a)) t (w t)) :
    (∑ t∈T, w t)≤variations d S a :=
  sign_variation h hs ha hp (RootMass.of_orders ht ho le_rfl)

end
end StructureCompetition.BinaryForms
