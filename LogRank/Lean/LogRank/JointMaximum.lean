module

public import LogRank.MassPenalty

/-! Both error colors enter the finite maximization. Empty sets are
excluded from the maximizer and from all divisions. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Correlation

open Finset LogRank.Positive
variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {f : X → Y → Bool} {b : Bool} {a D d : ℕ} {ε : ℝ}

theorem maximize (f : X → Y → Bool) (hε : 0 < ε) (a d D : ℕ) :
    ∃ (S : Finset X) (T : Finset Y) (b : Bool),
      S.Nonempty ∧ T.Nonempty ∧ Optimum f b ε a d D S T := by
  classical
  let F : Finset (Finset X × Finset Y × Bool) :=
    univ.filter fun w => w.1.Nonempty ∧ w.2.1.Nonempty
  have hn : F.Nonempty := ⟨(univ,univ,true),
    mem_filter.mpr ⟨mem_univ _,univ_nonempty,univ_nonempty⟩⟩
  let pen (A : Finset X) (B : Finset Y) (c : Bool) :=
    (max ε (rate f c A B))^a * ((stableCost (block f A B) d:ℝ)^D)^(a+1)
  have hp (A : Finset X) (B : Finset Y) (c : Bool) (ha : A.Nonempty) (hb : B.Nonempty) :
      0 < pen A B c := by
    let _ := ha.to_subtype
    let _ := hb.to_subtype
    exact mul_pos (pow_pos (lt_max_of_lt_left hε) _)
      (pow_pos (pow_pos (Nat.cast_pos.mpr (stableCost_pos _ _)) _) _)
  obtain ⟨⟨S,T,b⟩,hm,hh⟩ := F.exists_max_image (fun w =>
    vol w.1 w.2.1 / pen w.1 w.2.1 w.2.2) hn
  obtain ⟨hs,ht⟩ : S.Nonempty ∧ T.Nonempty := (mem_filter.mp hm).2
  refine ⟨S,T,b,hs,ht,fun A B c ha hb => ?_⟩
  rw [mul_assoc (vol A B),mul_assoc (vol S T)]
  exact (div_le_div_iff₀ (hp _ _ _ ha hb) (hp _ _ _ hs ht)).mp
    (hh (A,B,c) (mem_filter.mpr ⟨mem_univ _,ha,hb⟩))

omit [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] in
theorem Optimum.inner {S : Finset X} {T : Finset Y} (h : Optimum f b ε a d D S T) :
    Optimum (block f S T) b ε a d D univ univ := by
  intro A B c ha hb
  have ha' : (ambient A).Nonempty := card_pos.mp (by rw [stable_ambient_card]; exact card_pos.mpr ha)
  have hb' : (ambient B).Nonempty := card_pos.mp (by rw [stable_ambient_card]; exact card_pos.mpr hb)
  have hh := h (ambient A) (ambient B) c ha' hb'
  unfold vol at *
  rw [stable_ambient_card,stable_ambient_card,inside_rate] at hh
  rw [card_univ,card_univ,Fintype.card_coe,Fintype.card_coe,full_rate]
  have hc : stableCost (block (block f S T) univ univ) d ≤ stableCost (block f S T) d :=
    stableCost_restrict _ d Subtype.val Subtype.val
  have hd := stableCost_ambient f d A B
  have hz : 0 ≤ max ε (rate f b S T) := le_max_of_le_right (by unfold rate; positivity)
  have hz' : 0 ≤ max ε (rate (block f S T) c A B) := le_max_of_le_right
    (by unfold rate; positivity)
  apply le_trans _ (hh.trans _)
  · gcongr
  gcongr

end LogRank.Correlation
