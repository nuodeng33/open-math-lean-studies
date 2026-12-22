module

public import StructureCompetition.BinaryForms.ArcRigidity

/-! A comparison at one extra angle also handles coincident last contacts without assuming simplicity. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d : ℕ} {P Q : ℝ[X]} {S T : Finset ℝ} {b : ℝ}

theorem ArcChain.rigid (h : ArcChain d P b S) (k : ArcChain d Q b T)
    (hs : S.Nonempty) (ht : T.Nonempty) (hc : S.card+1=d) (hd : T.card+1=d)
    (he : traceForm d P (b+π)=traceForm d Q (b+π))
    (hv : traceForm d P (S.max' hs)=traceForm d Q (T.max' ht)) : P=Q := by
  rcases lt_trichotomy (S.max' hs) (T.max' ht) with hl|hl|hl
  · exact h.earlier k hs ht hc he hv hl
  · by_contra hn
    have hz : ∃ x∈Ioo (S.max' hs) (b+π), traceForm d (P-Q) x≠0 := by
      by_contra! hz
      obtain ⟨Z,hZ,hs',hcard⟩ := Set.Infinite.exists_subset_ncard_eq
        (Set.Ioo_infinite (h.location _ (S.max'_mem hs)).2) (d+1)
      have hm := RootMass.of_orders (S := hs'.toFinset) (a := b) (w := fun _ => 1)
        (f := traceForm d (P-Q)) (fun x hx => by
          have hh := hZ (hs'.mem_toFinset.mp hx)
          exact ⟨(h.location _ (S.max'_mem hs)).1.trans hh.1,hh.2.le⟩)
        (fun x hx => ⟨hz x (hZ (hs'.mem_toFinset.mp hx)),trivial⟩) le_rfl
      have hv' := hm.degree (h.form.sub k.form) (sub_ne_zero.mpr hn)
      rw [Finset.sum_const,smul_eq_mul,mul_one,←Set.ncard_eq_toFinset_card _ hs',hcard] at hv'
      omega
    obtain ⟨x,hx,hne⟩ := hz
    rcases lt_or_ge (traceForm d P (S.max' hs)*traceForm d (P-Q) x) 0 with hu|hu
    · exact hn (h.overrun k hs hc he hx (fun _ => hu) (fun hy => (hne hy).elim))
    have hq : traceForm d (Q-P) x= -traceForm d (P-Q) x := by rw [trace_sub,trace_sub,neg_sub]
    apply hn
    symm
    refine k.overrun h ht hd he.symm (hl ▸ hx) (fun _ => ?_) ?_
    · rw [←hv,hq,mul_neg,neg_lt_zero]
      exact lt_of_le_of_ne hu (mul_ne_zero (h.active _ (S.max'_mem hs)).ne hne).symm
    exact fun hy => ((neg_ne_zero.mpr hne) (hq.symm.trans hy)).elim
  exact (k.earlier h ht hs hd he.symm hv.symm hl).symm

end
end StructureCompetition.BinaryForms
