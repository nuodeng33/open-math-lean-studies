module
public import EntropyLower
@[expose] public section
namespace StructureCompetition.Angular.WeightedCube
open Finset Real
noncomputable section
/-- Full deterministic decoder on arbitrary messages (probabilities depend on the input). -/
def MessageCode {s : ℕ} (A : Type*) [Fintype A] (d : A → Word s) (D : ℝ) : Prop :=
  ∀σ : Word s, ∃ p : A → ℝ, (∀a,0≤p a) ∧ (∑a,p a)=1 ∧
    ∀i, (∑a,if σ i=(d a) i then 0 else p a)≤D
/-- Sum probabilities over equal decoder words; every single-bit error is preserved. -/
theorem dedup_messages {s : ℕ} {A : Type*} [Fintype A] (d : A → Word s)
    (p : A → ℝ) (hp : ∀a,0≤p a) (hsum : (∑a,p a)=1) :
    let T:=univ.image d
    ∃ l : Word s → ℝ, (∀τ∈T,0≤l τ) ∧ (∑τ∈T,l τ)=1 ∧
       ∀σ i,bitError T l σ i=∑a,if σ i=(d a) i then 0 else p a := by
  classical
  let T := univ.image d
  let l (τ : Word s) := ∑a ∈ univ.filter (fun a => d a=τ),p a
  have hmaps : ∀a∈(univ:Finset A),d a∈T := fun a h => mem_image_of_mem _ h
  refine ⟨l,fun _ _ => sum_nonneg fun a _=>hp a,?_,?_⟩
  · exact (sum_fiberwise_of_maps_to hmaps p).trans hsum
  intro σ i
  unfold bitError
  rw [← sum_fiberwise_of_maps_to hmaps (fun a=>if σ i=(d a) i then 0 else p a)]
  apply sum_congr rfl
  intro τ _
  by_cases eq : σ i=τ i
  · rw [ite_eq_left eq]
    symm
    apply sum_eq_zero
    intro a ha
    rw [(mem_filter.mp ha).2,ite_eq_left eq]
  · rw [ite_eq_right eq]
    apply sum_congr rfl
    intro a ha
    rw [(mem_filter.mp ha).2,ite_eq_right eq]

theorem K_le_messages {s : ℕ} (hs : 0<s) {D : ℝ} (hD : 0≤D)
    {A : Type*} [Fintype A] [Nonempty A] (d:A→Word s) (h:MessageCode A d D) :
    K s D hs hD ≤ Fintype.card A := by
  classical
  let T:=univ.image d
  have ht : T.Nonempty:=univ_nonempty.image d
  have hh : sSup (cubeValues T ht)≤D := by
    apply loss_of_encoder hs
    intro σ
    obtain ⟨p,hn,hm,he⟩:=h σ
    obtain ⟨l,ln,lm,le⟩:=dedup_messages d p hn hm
    exact ⟨l,ln,lm,fun i=>(le σ i).trans_le (he i)⟩
  exact (K_min hs hD ⟨T,ht,rfl,hh⟩).trans (card_image_le.trans (by simp))

/-- On the menu attaining the minimum, use its words directly as messages. -/
theorem K_is_messages {s : ℕ} (hs : 0<s) {D : ℝ} (hD : 0≤D) (half : D≤1/2) :
    ∃ T : Finset (Word s), T.Nonempty ∧ T.card=K s D hs hD ∧
      MessageCode T (fun t=>t.val) D := by
  classical
  obtain ⟨T,ht,hcard,hloss⟩:=K_attained hs hD
  refine ⟨T,ht,hcard,?_⟩
  intro σ
  obtain ⟨l,ln,lm,le⟩:= (encoder_threshold_iff hs T ht half).mp hloss σ
  refine ⟨fun a=>l a.val, fun a=>ln _ a.property,?_,?_⟩
  · simpa only [← Finset.sum_attach T,Finset.attach_eq_univ] using lm
  · intro i
    have hh:=le i
    unfold bitError at hh
    rw [← Finset.sum_attach T,Finset.attach_eq_univ] at hh
    exact hh
#print axioms dedup_messages
#print axioms K_is_messages
end
end StructureCompetition.Angular.WeightedCube
