import SixBPhysicalOriginal
open Polynomial MultiplicationBudget Set
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

/-- The original descending quotient uses exactly slots 32..13,
none of the four arbitrary free output slots. -/
theorem sixQuotStage_add_free (tau kap:ℝ) (Y E:Fin 33→ℝ) (G:Fin 13→ℝ)
    (hE:∀ k:Fin 33,¬freeSlot k.val→E k=0) (p:ℕ):
    sixQuotStage tau kap (Y+E) G p=sixQuotStage tau kap Y G p:=by
  induction p with
  | zero=>rfl
  | succ p ih=>
    by_cases hp:p<20
    · have he:E ⟨32-p,by omega⟩=0:=hE ⟨32-p,by omega⟩ (by change ¬freeSlot (32-p); unfold freeSlot; omega)
      simp [sixQuotStage,hp,ih,Pi.add_apply,he]
    · simp [sixQuotStage,hp,ih]

theorem sixQuot_add_free (tau kap:ℝ) (Y E:Fin 33→ℝ) (G:Fin 13→ℝ)
    (hE:∀ k:Fin 33,¬freeSlot k.val→E k=0):
    sixQuot tau kap (Y+E) G=sixQuot tau kap Y G :=
  sixQuotStage_add_free tau kap Y E G hE 20

theorem sixW_add_free_nonfree (tau kap:ℝ) (Y E:Fin 33→ℝ) (F:Fin 21→ℝ) (G:Fin 13→ℝ)
    (hE:∀ k:Fin 33,¬freeSlot k.val→E k=0) (k:Fin 34) (hk:¬freeSlot k.val):
    sixW tau kap (Y+E) F G k=sixW tau kap Y F G k:=by
  by_cases hi:k.val<33
  · have he:=hE ⟨k.val,hi⟩ hk
    simp [sixW,Pi.sub_apply,padSlots,hi,Pi.add_apply,he]
  · simp [sixW,Pi.sub_apply,padSlots,hi]

/-- Restore original unrestricted free rows without introducing a seventh
multiplication, by reusing the actual root proof on the modified target. -/
theorem sixB_physical_with_free (R c γ g r6 n4 n2 n0 lam s q v r5 n1 xi:ℝ)
    (Y E:Fin 33→ℝ) (hE:∀ k:Fin 33,¬freeSlot k.val→E k=0) (hy32:Y 32=1) (hy31:Y 31=0) (hy30:Y 30=0) (hy29:Y 29=1) (hy27:Y 27=xi)
    (heq:
      let tau:=γ^2*R^3; let kap:= -c*γ^2*R^4
      let d:ℝ:= -3/2; let e:ℝ:=(1-3*v)/2; let z:=v+xi/3-e
      let gh:=g-d; let A:=r6-tau*v*e-gh; let B:=r5-z*d-gh*v
      let H:=sixHvec v z; let L:=sixLvec d e
      let T:=sixTvec tau kap v z d e lam A B
      let G:=sixGvec T H gh n4 n2 n1 n0
      let F:=sixQuot tau kap Y G
      let W:=sixW tau kap Y F G
      let JDR:=sixJD tau kap F T H L q s
      (∀ k:Fin 34,sixWActive k.val→W k=sixW_A W*padSlots T k+sixW_C W T*padSlots H k) ∧
      (∀ k:Fin 22,sixJDActive k.val→padSlots F k-slotConvolution tau kap JDR.J JDR.D k=
        JDR.w*padSlots T k+JDR.wh*padSlots H k)) :
    Computes (inputs ℝ) 6 (decodeSlots (evenGenerator R c) (oddGenerator R γ) (Y+E)) := by
  have hat (k:Fin 33) (hk:¬freeSlot k.val):(Y+E) k=Y k:=by
    simp [Pi.add_apply,hE k hk]
  apply sixB_physical_original R c γ g r6 n4 n2 n0 lam s q v r5 n1 xi (Y+E)
  · rw [hat 32 (by norm_num [freeSlot]),hy32]
  · rw [hat 31 (by norm_num [freeSlot]),hy31]
  · rw [hat 30 (by norm_num [freeSlot]),hy30]
  · rw [hat 29 (by norm_num [freeSlot]),hy29]
  · rw [hat 27 (by norm_num [freeSlot]),hy27]
  dsimp only at heq ⊢
  rw [sixQuot_add_free _ _ Y E _ hE]
  constructor
  · intro k hk
    let tau:=γ^2*R^3
    let kap:= -c*γ^2*R^4
    let d:ℝ:= -3/2
    let e:ℝ:=(1-3*v)/2
    let z:=v+xi/3-e
    let gh:=g-d
    let A:=r6-tau*v*e-gh
    let B:=r5-z*d-gh*v
    let H:=sixHvec v z
    let T:=sixTvec tau kap v z d e lam A B
    let G:=sixGvec T H gh n4 n2 n1 n0
    let F:=sixQuot tau kap Y G
    let W:=sixW tau kap Y F G
    let W':=sixW tau kap (Y+E) F G
    change W' k=sixW_A W'*padSlots T k+sixW_C W' T*padSlots H k
    have hnon:¬freeSlot k.val:=by unfold sixWActive at hk; unfold freeSlot; omega
    have hsame :∀ k:Fin 34,¬freeSlot k.val→W' k=W k :=
      fun k hk=>sixW_add_free_nonfree tau kap Y E F G hE k hk
    have ha:sixW_A W'=sixW_A W:=hsame 12 (by norm_num [freeSlot])
    have hc:sixW_C W' T=sixW_C W T:=by
      unfold sixW_C
      have h8:=hsame (⟨8,by decide⟩:Fin 34) (by norm_num [freeSlot])
      rw [h8,ha]
    rw [hsame k hnon,ha,hc]
    exact heq.1 k hk
  · exact heq.2

#print axioms sixB_physical_with_free
end
end ChapterSixVolume
