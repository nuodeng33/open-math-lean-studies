import ProgramFourth

namespace MF25.OrdinaryGauge.AnalyticProgram
open StructureCompetition Physical45 Physical45.Weights Marks45 Polynomial
open Set Filter Topology
open scoped Polynomial ContDiff
noncomputable section
set_option maxRecDepth 5600
set_option maxHeartbeats 1250000

variable {U : Set Ambient} {n : ℕ} {S : Ambient → Bank n}
  {b : Ambient → ℝ} {p q : Ambient → ℝ[X]}
variable {τ : Ambient → ℝ} {w : Ambient → Eleven} {t : ℝ[X]}
variable {d : Ambient → Thirteen} {z : Ambient → Marks45.Chart} {v : Ambient → ℝ}

lemma PrefixRead.Nwire (h : PrefixRead U b S t τ w) (hu : Smooth U τ) (hd : Smooth U d) :
    Wire U b S (fun x => N t (C (τ x)*X) (w x) (d x)) := by
  have r (j : Fin 13) : Smooth U (fun x => d x j) := (contDiffOn_pi.mp hd) j
  exact h.octic.add (((h.quartic.scale (r 1)).add ((h.input.scale hu).scale (r 3))).add
    ((h.power hu).scale (r 5)))

lemma PrefixRead.Mwire (h : PrefixRead U b S t τ w) (hu : Smooth U τ) (hd : Smooth U d) :
    Wire U b S (fun x => M t (C (τ x)*X) (w x) (d x)) := by
  have r (j : Fin 13) : Smooth U (fun x => d x j) := (contDiffOn_pi.mp hd) j
  exact h.twelve.add ((((h.quartic.scale (r 2)).add ((h.input.scale hu).scale (r 4))).add
    ((h.power hu).scale (r 6))).scale (contDiffOn_const (c := 1/2)))

lemma PrefixRead.oldWire (h : PrefixRead U b S t τ w) (hu : Smooth U τ) (hd : Smooth U d) :
    Wire U b S (fun x => readout t (C (τ x)*X) (w x) (d x)) := by
  have r (j : Fin 13) : Smooth U (fun x => d x j) := (contDiffOn_pi.mp hd) j
  exact (((((h.twelve.scale (r 7)).add (h.octic.scale (r 8))).add
    (h.quartic.scale (r 9))).add (h.scalar (r 10))).add
    ((h.input.scale hu).scale (r 11))).add ((h.power hu).scale (r 12))

lemma PrefixRead.freeWire (h : PrefixRead U b S t τ w) (hw : Smooth U w) :
    Wire U b S (fun x => freePart t (C (τ x)*X) (w x)) :=
  (h.twelve.scale ((contDiffOn_pi.mp hw) 9)).add
    (h.octic.scale ((contDiffOn_pi.mp hw) 10))

lemma real_split {a : Ambient → ℝ} (hv : Smooth U v) (ha : Smooth U a)
    (guard : ∀ x ∈ U, 0 < 1-4*v x*a x)
    (hn : Wire U b S p) (hm : Wire U b S q) :
    Wire U b S (fun x => armLeft (v x) (a x) (p x) (q x)) ∧
    Wire U b S (fun x => armRight (v x) (a x) (p x) (q x)) := by
  have hl : Smooth U (fun x => armScale (v x) (a x)) := by
    have h : Smooth U (fun x => 1-4*v x*a x) := by unfold Smooth; fun_prop
    exact contDiffOn_const.add (h.sqrt (fun x hx => (guard x hx).ne'))
  have ne (x : Ambient) : armScale (v x) (a x) ≠ 0 := (zero_lt_one.trans_le (armScale_le _ _)).ne'
  exact ⟨(hn.scale (hl.div_const 2)).add (hm.scale hv),
    hm.add (hn.scale (((contDiffOn_const (c := 2)).mul ha).div hl (fun x _ => ne x)))⟩

theorem append_arm (hs : Stage U S)
    (h : PrefixRead U b S t τ (fun x => (z x).1))
    (hτ : Smooth U τ) (hz : Smooth U z) (hv : Smooth U v)
    (guard : ∀ x ∈ U, armGuard (z x) (v x)) :
    ∃ R : Ambient → ℝ[X], Stage U (extend S b R) ∧
      Wire U b (extend S b R) (fun x => V t (C (τ x)*X) (z x) (v x)) := by
  let d := fun x => interpolate (z x) (v x)
  have hd : Smooth U d := by
    unfold Smooth d interpolate
    fun_prop
  have hn := h.Nwire hτ hd
  have hm := h.Mwire hτ hd
  obtain ⟨hl,hr⟩ := real_split hv ((contDiffOn_pi.mp hd) 0) guard hn hm
  refine ⟨_,hs.push hl hr,((fresh U _ _ _).add ((h.oldWire hτ hd).old _)).congr ?_⟩
  intro x hx
  exact congrArg (fun p => p+readout t (C (τ x)*X) (z x).1 (d x))
    (arm_split (le_of_lt (guard x hx)) _ _)

theorem interpolate_arms {u : Ambient → ℝ} (hu : Smooth U u) (hv : Smooth U v)
    (hz : Smooth U z) (hn : ∀ x ∈ U, u x ≠ v x)
    (hu' : ∀ x ∈ U, root (z x) (u x)) (hv' : ∀ x ∈ U, root (z x) (v x))
    (hf : Wire U b S (fun x => V t (C (τ x)*X) (z x) (u x)))
    (hg : Wire U b S (fun x => V t (C (τ x)*X) (z x) (v x))) :
    Wire U b S (fun x => F t (C (τ x)*X) (z x)) ∧
      Wire U b S (fun x => G t (C (τ x)*X) (z x)) := by
  have inv : Smooth U (fun x => (v x-u x)⁻¹) :=
    (hv.sub hu).inv (fun x hx => sub_ne_zero.mpr (hn x hx).symm)
  have c : Smooth U (fun x => (z x).1 8) := by unfold Smooth; fun_prop
  have sl := (hg.sub hf).scale inv
  have it := hf.sub (sl.scale hu)
  exact ⟨(sl.sub (it.scale c)).congr fun x hx => (physical_recovery t _ (hn x hx) (hu' x hx) (hv' x hx)).1,
    it.congr fun x hx => (physical_recovery t _ (hn x hx) (hu' x hx) (hv' x hx)).2⟩

structure LastRead (U : Set Ambient) (b : Ambient → ℝ) (S : Ambient → Bank 8) (t : ℝ[X]) (τ : Ambient → ℝ)
    (z : Ambient → Marks45.Chart) : Prop extends Early U b S where
  hi : Wire U b S (fun x => F t (C (τ x)*X) (z x))
  lo : Wire U b S (fun x => G t (C (τ x)*X) (z x))
  extra : Wire U b S (fun x => freePart t (C (τ x)*X) (z x).1)

theorem six_gates (y : Center) (hb : Smooth U b) (hτ : Smooth U τ)
    (hz : Smooth U z) (hs : ∀ x ∈ U, Strict (z x)) :
    ∃ R : Ambient → Bank 8, Stage U R ∧ LastRead U b R y.t τ z := by
  have hw : Smooth U (fun x => (z x).1) := hz.fst
  obtain ⟨A,ha,h⟩ := four_gates y hb hτ hw (fun x hx => (hs x hx).fourth)
  have hp (x : Ambient) (hx : x ∈ U) : root (z x) (minus (z x)) :=
    (position_roots (hs x hx).distinct.le).mpr (Or.inr rfl)
  have hq (x : Ambient) (hx : x ∈ U) : root (z x) (plus (z x)) :=
    (position_roots (hs x hx).distinct.le).mpr (Or.inl rfl)
  have ho : Smooth U (fun x => ordered (z x)) :=
    fun x hx => (ordered_smooth (hs x hx).distinct).comp_contDiffWithinAt x (hz x hx)
  have hm : Smooth U (fun x => minus (z x)) := ho.snd.snd.snd.fst
  have hn : Smooth U (fun x => plus (z x)) := ho.snd.snd.snd.snd
  obtain ⟨p,h₅,hp'⟩ := append_arm ha h hτ hz hm (fun x hx => (hs x hx).split _ (hp x hx))
  obtain ⟨q,h₆,hq'⟩ := append_arm h₅ (h.old p) hτ hz hn (fun x hx => (hs x hx).split _ (hq x hx))
  obtain ⟨hf,hg⟩ := interpolate_arms hm hn hz (fun x hx => (position_order (hs x hx).distinct).ne)
    hp hq (hp'.old q) hq'
  exact ⟨_,h₆,((h.toEarly.old p).old q),hf,hg,((h.freeWire hw).old p).old q⟩

#print axioms real_split
#print axioms six_gates
end
end MF25.OrdinaryGauge.AnalyticProgram
