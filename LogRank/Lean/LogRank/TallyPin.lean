module

public import LogRank.TallyDeck

/-! Share a selected set of labels across a large family at a cost proportional to its own size. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Tally

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}


variable [Fintype Z] [Nonempty Z] {W : Words Z m} {S : Finset (Fin m)}

theorem pin_size (D : Deck Z X m h) (hw : W.Nonempty) (hs : Frozen W S)
    (P : Finset X → (Fin m → Z) → Prop)
    (hp : ∀ w ∈ W, ∃ H ⊆ D.labels w, H.card = k ∧ P H w) :
    ∃ H : Finset X, H.card = k ∧ ∃ V T, Trace W V S T (h*k) k ∧
      ∀ w ∈ V, P H w := by
  let Q (a : Fin k → D.Addr) (w : Fin m → Z) :=
    let H := univ.image (D.readAt w ∘ a)
    H.card = k ∧ P H w
  have hc : Fintype.card (Fin k → D.Addr) ≤ 2^(h*k) := by
    rw [Fintype.card_fun,Fintype.card_fin,pow_mul]
    exact Nat.pow_le_pow_left D.addresses _
  obtain ⟨a,U,hu,hq⟩ := bucket hw hs hc Q (by
    intro w i
    obtain ⟨H,hH,hk,he⟩ := hp w i
    obtain ⟨a,ha⟩ := D.record w H hH hk
    exact ⟨a,by unfold Q; rw [ha]; exact ⟨hk,he⟩⟩)
  obtain ⟨V,hv⟩ := expose hu.alive hu.fixed (D.slots a)
  obtain ⟨x,hx⟩ := hv.alive
  refine ⟨_,(hq x (hv.sub hx)).1,V,_,(hu.trans hv).weaken (by omega)
    (by have := D.slots_le a; omega),fun y hy => ?_⟩
  rw [D.same a x y (fun i hi => hv.fixed i (mem_union_right _ hi) x hx y hy)]
  exact (hq y (hv.sub hy)).2

theorem pin (D : Deck Z X m h) (hw : W.Nonempty) (hs : Frozen W S)
    (P : Finset X → (Fin m → Z) → Prop)
    (hp : ∀ w ∈ W, ∃ H ⊆ D.labels w, H.card ≤ 2^t ∧ P H w) :
    ∃ H : Finset X, ∃ V T,
      Trace W V S T (t+1+h*H.card) H.card ∧ ∀ w ∈ V, P H w := by
  let Q (i : Fin (2^t+1)) (w : Fin m → Z) :=
    ∃ H ⊆ D.labels w, H.card = i.val ∧ P H w
  have hc : Fintype.card (Fin (2^t+1)) ≤ 2^(t+1) := by
    rw [Fintype.card_fin,pow_succ]
    have : 0 < 2^t := by positivity
    omega
  obtain ⟨i,U,hu,hq⟩ := bucket hw hs hc Q (by
    intro w j
    obtain ⟨H,hH,hk,he⟩ := hp w j
    exact ⟨⟨H.card,Nat.lt_succ_of_le hk⟩,
      H,hH,rfl,he⟩)
  obtain ⟨H,he,V,T,hv,ht⟩ := pin_size D hu.alive hu.fixed P (k := i.val) hq
  exact ⟨H,V,T,by rw [he]; simpa only [zero_add] using hu.trans hv,ht⟩

end LogRank.Tally
