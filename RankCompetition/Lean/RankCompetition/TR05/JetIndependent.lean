module

public import RankCompetition.TR05.JetRelation

/-!
A basis of the expected size characterizes full rank. Discarding blocks or keeping initial segments preserves its independence.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

open Polynomial RankCompetition.TR05.Group RankCompetition.TR05.Confluence
variable {K Q I : Type} {b : I → ℕ} [DecidableEq K]

omit [DecidableEq K] in
theorem slots_size [Fintype I] [Fintype K] (b : I → ℕ) :
    Fintype.card (Slots b K) = (∑ i, b i) * Fintype.card K + Fintype.card I := by
  simp only [Slots,Fintype.card_sigma,Fintype.card_option,Fintype.card_prod,Fintype.card_fin,
    sum_add_distrib]
  simp [sum_mul,mul_comm]

def FullFrame (H : Chart K Q) (b : I → ℕ) : Prop :=
  ∃ p : I → K → ℝ[X], LinearIndependent ℝ (beams (b:=b) H.mask p)

theorem frame_iff [Fintype I] [Fintype K] [Fintype Q] (H : Chart K Q)
    (hb : ∀ i, 0 < b i) :
    FullFrame H b ↔ Attains (radialMask H) b ((∑ i, b i)*Fintype.card K + Fintype.card I) := by
  rw [← slots_size]
  constructor
  · rintro ⟨p,hp⟩
    apply free_columns _ hb (liftAlong b p (fun _ => 1))
    rw [linearIndependent_iff_card_eq_finrank_span] at hp
    exact hp.le.trans (Submodule.finrank_mono (embed_frame H hb p))
  · rintro ⟨x,hx⟩
    rw [tangent_columns _ hb] at hx
    let p : I → K → ℝ[X] := fun i k => input (x i) (some k)
    let a := fun i => path x i none
    have he : path x = liftAlong b p a := by funext i k; cases k <;> rfl
    rw [he] at hx
    exact ⟨p,linearIndependent_iff_card_eq_finrank_span.mpr
      ((hx.trans (Submodule.finrank_mono (bound_frame H hb p a))).antisymm
        (finrank_range_le_card _))⟩

section
variable {J : Type} {c : J → ℕ} (e : J ↪ I) (h : ∀ j, c j ≤ b (e j))

def includeSlots (e : J ↪ I) (h : ∀ j, c j ≤ b (e j)) : Slots c K → Slots b K :=
  fun z => ⟨e z.1, z.2.map (Prod.map id (Fin.castLE (h z.1)))⟩

include h in
omit [DecidableEq K] in
theorem includeSlots_inj :
    Function.Injective (includeSlots (K:=K) e h) := by
  rintro ⟨i,u⟩ ⟨j,w⟩ he
  obtain rfl : i = j := e.injective (congrArg Sigma.fst he)
  have hl := (Sigma.mk.inj he).2
  dsimp only at hl
  have h' := eq_of_heq hl
  cases u with
  | none => cases w <;> simp_all [includeSlots]
  | some u =>
    obtain ⟨k,v⟩ := u
    cases w with
    | none => simp at h'
    | some w =>
      obtain ⟨k',v'⟩ := w
      simp only [Option.map_some,Prod.map_apply, id_eq,Option.some.injEq,Prod.mk.injEq] at h'
      obtain ⟨rfl,hv⟩ := h'
      obtain rfl : v = v' := Fin.ext (congrArg (@Fin.val (b (e i))) hv)
      rfl

theorem FullFrame.restrict {H : Chart K Q} (e : J ↪ I)
    (h : ∀ j, c j ≤ b (e j)) (hf : FullFrame H b) :
    FullFrame H c := by
  obtain ⟨p,hp⟩ := hf
  have he : beams (b:=c) H.mask (fun j => p (e j)) = beams H.mask p ∘ includeSlots e h := by
    funext z
    obtain ⟨i,_ | ⟨k,v⟩⟩ := z <;> rfl
  exact ⟨_,he.symm ▸ hp.comp (includeSlots e h) (includeSlots_inj e h)⟩

end

end RankCompetition.TR05.Jet
