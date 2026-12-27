module

public import RankCompetition.NR01.CapSamples
public import RankCompetition.NR01.GaleTenWide

/-!
Two hidden vertices in a forty-two-vertex family must violate a checked rectangle or one of the individually verified angle obstructions.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Odd.Ten.Verify

open Nine (code code_inj)

variable {p w t a j d : ℕ} {bs : List Chunk} {ns : List ℕ} {X Y : Face}
    {u : Face → Fin 40} {rs : Records} {ts : Tickets}

theorem ticket_sound (ht : t < width) (hs : sample bs t = w)
    (hx : ns[a]? = some (code X)) (hy : ns[j]? = some (code Y))
    (h : Forty.Evidence (maskSets p w) {X,Y} u) (hc : hold p bs ns ts) :
    ∀ e ∈ ts.map exceptOne, Blocks t a j e := by
  intro e he
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp he
  have hq' : ticket p bs ns q = true := List.all_eq_true.mp hc q hq
  rw [ticket,Bool.and_eq_true,decide_eq_true_eq] at hq'
  obtain ⟨hr,hl⟩ := hq'
  intro h₁ h₂
  simp only [exceptOne,hit,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow,
    decide_eq_true_eq] at h₁ h₂
  have hi : atCut q = t ∧ rightOf q = j := by
    unfold width at ht hr h₂
    omega
  rw [hi.1,hi.2,show leftOf q = a by omega,hx,hy,Option.getD_some,Option.getD_some,hs] at hl
  rw [Finset.pair_comm] at h
  exact Forty.wide40 hl h

theorem failed_pair (ht : t < width) (b : BitRow bs w t) (hs : sample bs t = w)
    (ha : Frame (maskSets p w)) (h : Forty.Evidence (maskSets p w) {X,Y} u)
    (hsize : (maskSets p w).card = 42)
    (hx : ns[a]? = some (code X)) (hy : ns[j]? = some (code Y))
    (hj : j < a) (hm : a < ns.length) (hn : ns.length ≤ 128)
    (hp : painted ns d) (hv : validate p bs ns d rs) (hz : hold p bs ns ts)
    (hc : doScan p bs ns rs ts 0 ns.length) : False := by
  have hX : X ∈ maskSets p w := h.sub (by simp)
  have hY : Y ∈ maskSets p w := h.sub (by simp)
  have ht₁ := (see_iff b p (ha.complete X hX)).mpr hX
  have ht₂ := (see_iff b p (ha.complete Y hY)).mpr hY
  apply row_failure _ ht hj (hm.trans_le hn) (see p bs) hx hy ht₁ ht₂
    (Nat.zero_le _) (by simpa using hm : a < 0 + ns.length) hc
  intro e he
  rcases List.mem_append.mp he with he|he
  · exact table_sound b ht (hj.trans (hm.trans_le hn)) hx hy ha h.toBasic40 hsize
      (exact_entries hp hv) e he
  exact ticket_sound ht hs hx hy h hz e he

theorem name_index (hp : completeRow p) (h : namesFit p ns)
    (hx : X ∈ maskSets p w) : ∃ i < ns.length, ns[i]? = some (code X) := by
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp (name_mem hp h hx)
  exact ⟨i,hi,by rw [List.getElem?_eq_getElem hi,he]⟩

def Verified42 (p : ℕ) (bs : List Chunk) :=
  ∀ w ∈ bs.flatMap unpackBlock, (maskSets p w).card = 42 → Frame (maskSets p w) →
    ∀ (H : Family) (u : Face → Fin 40), H.card = 2 → ¬Forty.Evidence (maskSets p w) H u

theorem piece_valid (hg : gate p bs ns d) (hv : validate p bs ns d rs)
    (hz : hold p bs ns ts) (hc : doScan p bs ns rs ts 0 ns.length) : Verified42 p bs := by
  intro w hw hsize ha H u hh h
  obtain ⟨X,Y,hne,rfl⟩ := Finset.card_eq_two.mp hh
  simp only [gate,Bool.and_eq_true,decide_eq_true_eq] at hg
  obtain ⟨⟨⟨⟨hlen,hfull⟩,hf⟩,hp⟩,hrow⟩ := hg
  have hn : ns.length ≤ 128 := by
    simp only [namesFit,Bool.and_eq_true,decide_eq_true_eq] at hf
    exact hf.1
  obtain ⟨t,_,b,hs⟩ := sample_for_member hlen hw
  have ht : t < width := by
    by_contra! htw
    have hz' := Nat.testBit_lt_two_pow (hfull.trans_le (Nat.pow_le_pow_right (by decide) htw))
    exact (by decide : true ≠ false) (b.active.symm.trans hz')
  obtain ⟨a,ha',hx⟩ := name_index hrow hf (show X ∈ maskSets p w from h.sub (by simp))
  obtain ⟨j,hj',hy⟩ := name_index hrow hf (show Y ∈ maskSets p w from h.sub (by simp))
  rcases lt_trichotomy j a with hj|rfl|hj
  · exact failed_pair ht b hs ha h hsize hx hy hj ha' hn hp hv hz hc
  · exact hne (code_inj (Option.some.inj (hx.symm.trans hy)))
  rw [Finset.pair_comm] at h
  exact failed_pair ht b hs ha h hsize hy hx hj hj' hn hp hv hz hc

theorem CompleteBand.valid (h : CompleteBand p bs) : Verified42 p bs := by
  induction h with
  | piece hg hv hz hc => exact piece_valid hg hv hz hc
  | join _ _ ih ik =>
    intro w hw
    rw [List.flatMap_append,List.mem_append] at hw
    exact hw.elim (ih w) (ik w)

end RankCompetition.NR01.Odd.Ten.Verify
