module

public import StructureCompetition.PencilSelection.MinorLimit

/-!
# Only the ordinary prefix survives the four head tests

PAIR-OBSTRUCTION.md §§1–4. Use the division-free recovery of
the subspace. No nonzero residue of the prefix is needed for
this implication, which also applies to pairs off the weak locus.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

open SharedReadout

structure PairGuards (F G : ℝ[X]) : Prop where
  first : ratioAt F G 6 ≠ 0
  second : ratioAt F G 7 ≠ 0
  direct : chi F G ≠ 0
  mixed : mixedMinor F G ≠ 0

variable {p q : ℕ → ℝ[X]} {P : Prefix} {F G : ℝ[X]}

theorem PairGuards.eventually (h : PairGuards F G)
    (hp : CoeffLimit p F) (hq : CoeffLimit q G)
    (hs : StandardPair F G) (he : ∀ᶠ n in atTop, StandardPair (p n) (q n)) :
    ∀ᶠ n in atTop, PairGuards (p n) (q n) := by
  have hr := hp.ratioAt_tendsto hq hs he
  have hm := hp.mixedMinor_tendsto hq hs he h.first h.second
  filter_upwards [(hr 6).eventually_ne h.first,(hr 7).eventually_ne h.second,
    (hp.chi hq).eventually_ne h.direct,hm.eventually_ne h.mixed] with _ ha hb hc hd
  exact ⟨ha,hb,hc,hd⟩

theorem PairGuards.ordinary (h : PairGuards F G) (hs : StandardPair F G)
    (hc : F.coeff 23 = 0) (hj : Joint24 F G) : OrdinaryPair F G := by
  obtain ⟨V,A,hf,hg,_⟩ := hj.trace hs
  rcases A.prefixData.pattern.2.2.2.1 with ht|ht|ht
  · exact (h.first (SixPair.small_serial (A.fourth_ten ht) (by omega) hf hg hs)).elim
  · rcases A.dependence with hd|hd
    · exact ⟨V,A,hf,hg,ht,hd⟩
    exact (h.first (SixPair.small_serial hd ht.le hf hg hs)).elim
  rcases A.dependence with hd|hd
  · exact (h.direct (SixPair.direct_zero ht hd hf hg hs hc)).elim
  exact (h.mixed (SixPair.mixed_zero ht hd hf hg hs hc h.first h.second)).elim

theorem PairGuards.closure (h : PairGuards F G) (hs : StandardPair F G)
    (hf : F ∈ P.V*P.V) (hg : G ∈ P.V*P.V) (hc : CenteredApprox F G) :
    image (P.plane F G) ∈ grass (programs 6) := by
  obtain ⟨p,q,hp,hq,he⟩ := hc
  refine ordinary_forces_closure hs hf hg hp hq ?_
  filter_upwards [he,h.eventually hp hq hs (he.mono fun _ hn => hn.1)] with n hn hg
  exact ⟨hn.1,hn.2.1,hg.ordinary hn.1 hn.2.1 hn.2.2⟩

end
end StructureCompetition.PencilSelection
