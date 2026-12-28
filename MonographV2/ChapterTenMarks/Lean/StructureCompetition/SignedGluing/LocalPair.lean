module

public import StructureCompetition.SignedGluing.PairFrame

/-!
# A local description of every competing six-gate program

SIGNED-GLUING.md §3. The competing pair may have arbitrary leading
scales and centers. The ordinary-history guards are required only at
the fixed limiting pair.
-/

@[expose] public section
namespace StructureCompetition.SignedGluing
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

def decoded (L : Retract) (x : TrialSpace) :=
  (pairBase x).h ≠ 0 ∧
  trialTop x = assembly (pairBase x) (firstFrame L x) ∧
  secondTrial x = frame (pairBase x) (secondFrame L x) ∧
  ChartPair (pairBase x) (trialTop x) (secondTrial x)

variable {x : TrialSpace} {P : Prefix} {L : Retract} {f g : ℝ[X]}

theorem PairAt.guarded (h : PairAt P f g) (hg : PairGuards f g) :
    GuardedTrial (packed f g) := by
  have hi : InRows (upper (packed f g)) (lower (packed f g)) := by
    rw [h.unpack.1,h.unpack.2,InRows,eraseHead,
      coeff_eq_zero_of_natDegree_lt (h.standard.deg2.trans_lt (by decide : 20 < 24)),
      map_zero,zero_mul,sub_zero]
    exact ⟨h.standard.deg1.le,h.standard.deg2.le⟩
  refine ⟨hi,h.fixed.1,fun _ => ?_⟩
  change PairGuards (trialTop (packed f g)) (secondTrial (packed f g))
  rwa [h.fixed.2.1,h.fixed.2.2]

theorem joint_decoded (h : PairWindow x) (hl : IsUnit (compression L (pairBase x)))
    (hu : Usable (upper x) (lower x)) (hj : x ∈ jointImage) : decoded L x := by
  have he : Joint24 (upper x) (lower x) := by
    obtain ⟨p,q,hp,rfl⟩ := hj
    change Joint24 (upper (packed p q)) (lower (packed p q))
    rw [upper_packed (hp.1.trans (by decide)),lower_packed (hp.2.1.trans (by decide))]
    exact hp
  obtain ⟨hd,hj'⟩ := he.trial h.1
  obtain ⟨hs,hc⟩ := h.1.centered hd
  obtain ⟨Q,hQ,hc'⟩ := ordinary_chart ((hu.2 hd).ordinary hs hc hj') hs hc
  have ht : pairTable x = Q.table := recoveredTable_eq hs hQ.first hQ.second
  have hh := h.2
  rw [ht,Q.table_res] at hh
  have hb : pairBase x = Q := by rw [pairBase,ht,Prefix.table_inverse hh]
  obtain ⟨u,v,hf,hg⟩ := hQ.coordinates
  have hu' : trialTop x = assembly (pairBase x) u := by rw [hb];exact hf
  have hv' : secondTrial x = frame (pairBase x) v := by rw [hb];exact hg
  rw [decoded,read_first hl hu',read_second hl hv',hb]
  exact ⟨hh,hf,hg,hc'⟩

theorem PairAt.local_pair (h : PairAt P f g) (hh : P.h ≠ 0) (hg : PairGuards f g)
    (hl : compression L P = 1) :
    ∀ᶠ y in 𝓝 (packed f g), y ∈ jointImage → decoded L y := by
  obtain ⟨hw,hb⟩ := h.read hh
  filter_upwards [hw.near,hw.unit (L:=L) (by rwa [hb]),(h.guarded hg).nearby] with y hy hx hu
  exact joint_decoded hy hx hu

end
end StructureCompetition.SignedGluing
