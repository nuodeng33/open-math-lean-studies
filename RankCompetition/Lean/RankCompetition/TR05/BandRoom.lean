module

public import RankCompetition.TR05.BandExtension

/-!
The rank test after restriction to one coefficient row. The internal
mixed points and the external value-derivative pairs use disjoint
indices. All these row tests can therefore be required simultaneously.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Confluence.Band

open RankCompetition.TR05.Group RankCompetition.TR05.Group.Chart
variable {K Q : Type}

variable (C : Chart K Q) {I : Type} {k : ℕ}

def Fits (k : ℕ) : Prop :=
  ∃ z : Fin k → Jet K, ∀ u : Fin k → Local K,
    (∑ i, main C (z i) (u i)) = 0 → u = 0

theorem independent {s : Finset I} (h : Fits C s.card) :
    ∃ z : I → Jet K, Function.Injective (rows (main C) s z) := by
  obtain ⟨y,hy⟩ := h
  let e : ↥s ≃ Fin s.card := Fintype.equivFinOfCardEq (Fintype.card_coe _)
  let z (i : I) := if hi : i ∈ s then y (e ⟨i,hi⟩) else 0
  refine ⟨z,LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)⟩
  intro u hu
  have he : u ∘ e.symm = 0 := by
    apply hy
    rw [← e.sum_comp]
    change (∑ i : s, main C (z i) (u i)) = 0 at hu
    simpa [z,Subtype.property] using hu
  funext i
  simpa using congrFun he (e i)

variable [Fintype I] [DecidableEq I]

def Room (s : Finset I) (z : I → Jet K) : Prop :=
  Function.Injective ((rows (main C) s z).coprod (rows (side C) sᶜ z))

theorem cancel {s : Finset I} {z : I → Jet K} (h : Room C s z)
    (v : I → Local K) (w : I → Outer)
    (he : ∑ i ∈ s, main C (z i) (v i) + ∑ i ∈ sᶜ, side C (z i) (w i) = 0) :
    (∀ i ∈ s, v i = 0) ∧ ∀ i ∈ sᶜ, w i = 0 := by
  rw [← rows_apply,← rows_apply] at he
  have he' : ((fun i : s => v i),fun i : ↥(sᶜ) => w i) = 0 :=
    h (he.trans (map_zero _).symm)
  exact ⟨fun i hi => congrFun (congrArg Prod.fst he') ⟨i,hi⟩,
    fun i hi => congrFun (congrArg Prod.snd he') ⟨i,hi⟩⟩

variable [Fintype Q]

theorem main_poly (a : Local K) : PMap (fun z => main C z a) :=
  doublet_poly C (a.1,0,a.2)

theorem side_poly (a : Outer) : PMap (fun z => side C z a) :=
  (PMap.smul (IsPoly.const a.1) (C.poly_val PMap.fst)).add
    (PMap.smul (IsPoly.const a.2) (C.poly_der PMap.fst PMap.snd))

variable [Fintype K]

set_option maxHeartbeats 500000 in
theorem general_room {s : Finset I} (hf : Fits C s.card)
    (hc : s.card * (2 * Fintype.card K + 1) + (sᶜ).card * 2 ≤ Fintype.card Q) :
    General (Room C s) := by
  obtain ⟨x,hx⟩ := independent C (s:=s) hf
  obtain ⟨y,hy⟩ := enlarge C hx (s:=sᶜ) (by
    rw [finrank_pi_fintype]
    simp only [Local,Tang,Pt,finrank_prod,Module.finrank_self,finrank_pi,
      sum_const,card_univ,Fintype.card_coe,smul_eq_mul]
    rw [show 1 + Fintype.card K + Fintype.card K = 2 * Fintype.card K + 1 by omega]
    exact hc)
  let z (i : I) := if i ∈ s then x i else y i
  have hz : Room C s z := by
    unfold Room
    rw [rows_congr (main C) (z:=z) (s:=s) (y:=x) (fun i hi => ite_eq_left hi),
      rows_congr (side C) (z:=z) (s:=sᶜ) (y:=y)
        (fun i hi => ite_eq_right (mem_compl.mp hi))]
    exact hy
  refine general_injective
    (fun w => (rows (main C) s w).coprod (rows (side C) sᶜ w)) ?_ (a:=z) hz
  intro v
  exact (rows_poly s (main_poly C) v.1).add (rows_poly sᶜ (side_poly C) v.2)

end RankCompetition.TR05.Confluence.Band
