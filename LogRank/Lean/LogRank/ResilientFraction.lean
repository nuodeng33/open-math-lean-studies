module

public import LogRank.ResilientWeight

/-! Fractional covers, panel counts and competition gaps persist under simultaneous domain and entry changes. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Resilient

open Finset Matrix LogRankConjecture Evasive
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

variable {s u v g N : ℕ} {F : Fin m → Fin m → Bool}
variable [Fintype X] [Fintype Y] {l : X ↪ Fin m} {e : Y ↪ Fin m} {G : X → Y → Bool}

open BlockLift StructureCompetition

theorem fractional [Fintype I] (hf : Both F r 8) (hr : (commMatrix F).rank = r)
    (hr' : 2 ≤ r) (hd : Error F l e G d) (hk : 4*(d+k) ≤ 3*r) (hp : 0 < k)
    (a : Bool) (U : I → Set X) (V : I → Set Y) (w : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hu : ∀ i, Panels.Panel G (U i) (V i) k)
    (hc : ∀ x y, G x y = a → 1 ≤ ∑ i, if x ∈ U i ∧ y ∈ V i then w i else 0) :
    (min (Fintype.card X) (Fintype.card Y) : ℕ) ≤
      ((∑ i, w i)+1)*(cap r d k : ℝ) := by
  have hn := narrow hf hr hd hk hr'
  obtain ⟨S,hs,he⟩ := matching hn hp a
  have ht := weighted hn hs U V w hw hu hc
  rw [add_mul,one_mul]
  exact (show ((min (Fintype.card X) (Fintype.card Y) : ℕ):ℝ) ≤
    S.card+(cap r d k:ℝ) by exact_mod_cast he).trans (add_le_add ht le_rfl)

theorem expensive (hf : Both F r 8) (hr : (commMatrix F).rank = r)
    (hr' : 2 ≤ r) (hd : Error F l e G d) (hk : 4*(d+k) ≤ 3*r) (hp : 0 < k)
    {a : Bool} (hc : Panels.Family G a t k) :
    min (Fintype.card X) (Fintype.card Y) ≤ (t+1)*cap r d k := by
  obtain ⟨U,V,hu,hv⟩ := hc
  have hh := fractional hf hr hr' hd hk hp a U V (fun _ => 1) (fun _ => zero_le_one) hv
    (fun x y h => by
      obtain ⟨i,hi,hj⟩ := hu x y h
      apply le_trans _ (single_le_sum (s := univ)
        (f := fun j => if x ∈ U j ∧ y ∈ V j then (1:ℝ) else 0)
        (fun j _ => by split <;> norm_num) (mem_univ i))
      simp [hi,hj])
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hh
  exact_mod_cast hh

theorem persistent (hf : Both F r 8) (hr : (commMatrix F).rank = r)
    (hr' : 2 ≤ r) (hd : Error F l e G d) (he : 16*d ≤ r)
    (a : Bool) (ht : 0 < t)
    (hs : (t+1)*cap r d 1 < min (Fintype.card X) (Fintype.card Y)) : SwitchGap G a t := by
  have hn : ¬ Covers G a t := by
    intro hc
    obtain ⟨U,V,hu,hv⟩ := Panels.of_cover hc
    have h₁ : a.toNat ≤ 1 := by cases a <;> decide
    exact hs.not_ge (expensive (a := a) (k := 1) hf hr hr' hd (by omega) (by decide)
      ⟨U,V,hu,fun i S T _ _ u v hx hy => (hv i S T u v hx hy).trans h₁⟩)
  exact ⟨hn,(no_cover_iff_gap _ _ ht).mp hn,rect_adaptive _ _,fun h => h.gap ht hn⟩

end LogRank.Resilient
