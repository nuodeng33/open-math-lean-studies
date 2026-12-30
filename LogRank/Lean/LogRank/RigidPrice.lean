module

public import LogRank.RigidPriceBit
public import LogRank.RigidPriceColumn
public import LogRank.RowCodes

/-! Exact growth at an interior layer leaves at most r + 1 distinct
Boolean columns. The right party sends an address and the left party
returns its bit. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Layers

open Finset Matrix Module LogRankConjecture

variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
  {r d : ℕ} {f : X → Y → Bool}

theorem rigid_code (hr : (commMatrix f).rank ≤ r) (hd : 1 ≤ d) (hdr : d < r)
    (he : finrank ℝ (Halo.degree f (d+1)) * volume r d =
      finrank ℝ (Halo.degree f d) * volume r (d+1)) :
    ∃ (c : Fin (r+1) → Y) (msg : Y → Fin (r+1)), ∀ x y, f x y = f x (c (msg y)) := by
  obtain ⟨hs,h₂⟩ := rigid_growth hr hd hdr he
  obtain ⟨b,_,hb⟩ := code_columns (Paths.signed f)
  have h (y : Y) : ∃ i, ∀ x, f x y = f x (b i) := by
    obtain ⟨i,hi⟩ := signed_choice b hb h₂ y
    rcases hi with hp|hn
    · exact ⟨i,bit_eq hp⟩
    have hh := (opposite_rank hn).trans hr
    omega
  choose m hm using h
  refine ⟨fun i => b (Fin.cast hs.symm i),fun y => Fin.cast hs (m y),?_⟩
  intro x y
  simpa using hm y x

theorem rigid_columns (hr : (commMatrix f).rank ≤ r) (hd : 1 ≤ d) (hdr : d < r)
    (he : finrank ℝ (Halo.degree f (d+1)) * volume r d =
      finrank ℝ (Halo.degree f d) * volume r (d+1)) :
    Fintype.card (Set.range (Function.swap f)) ≤ r+1 := by
  classical
  obtain ⟨c,msg,hm⟩ := rigid_code hr hd hdr he
  let g : Fin (r+1) → Set.range (Function.swap f) :=
    fun i => ⟨Function.swap f (c i),Set.mem_range_self _⟩
  have hg : Function.Surjective g := by
    rintro ⟨_,⟨y,rfl⟩⟩
    exact ⟨msg y,Subtype.ext (funext fun x => (hm x y).symm)⟩
  exact (Fintype.card_le_of_surjective g hg).trans_eq (Fintype.card_fin _)

theorem rigid_protocol (hr : (commMatrix f).rank ≤ r) (hd : 1 ≤ d) (hdr : d < r)
    (he : finrank ℝ (Halo.degree f (d+1)) * volume r d =
      finrank ℝ (Halo.degree f d) * volume r (d+1)) :
    Computes f (Nat.clog 2 (r+1) + 1) := by
  obtain ⟨c,msg,hm⟩ := rigid_code hr hd hdr he
  obtain ⟨P,hp,hP⟩ := sendRight
    ((Fintype.card_fin (r+1)).trans_le (Nat.le_pow_clog (by decide : 1 < 2) (r+1))) msg
    (fun i => Protocol.sendLeft (fun x => f x (c i)) Protocol.leaf)
    (d := 1) (fun _ => le_rfl)
  exact ⟨P,funext fun x => funext fun y => (hP x y).trans (hm x y).symm,hp⟩

end LogRank.Layers
