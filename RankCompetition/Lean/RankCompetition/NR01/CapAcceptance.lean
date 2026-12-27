module

public import RankCompetition.NR01.CapStamp
public import RankCompetition.NR01.CapRows

/-!
The intermediate mask triples can be computed in small batches. Equality of all three fields is checked before the tables are used for the joint elimination.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Odd.Ten.Verify

open Nine (code test_code code_inj code_lt code_insert)

variable {A H : Family} {U L X Y : Face} {i k : Label}
    {bs : List Chunk} {p w t : ℕ}

variable {ns : List ℕ} {a j : ℕ}

theorem stamp_same {m q : ℕ} {get : ℕ → ℕ} {s : Stamp}
    (h : agrees ns m get q s) : stamp ns m get q = s := by
  cases s
  unfold agrees at h
  cases hz : stamp ns m get q
  simp_all

lemma event_mem {e : Event} (q m : ℕ) (get : ℕ → ℕ)
    (h : e ∈ (stamp ns m get q).events) : e ∈ rosterEvents ns m get [q] := by
  refine List.mem_flatMap.mpr ⟨q,List.mem_singleton_self _,?_⟩
  dsimp only
  unfold stamp at h
  dsimp only at h
  split at h
  · rename_i hq
    rw [ite_eq_left hq]
    unfold Stamp.events at h
    split at h
    · exact List.mem_cons.mpr (.inl (List.mem_singleton.mp h))
    exact h
  rename_i hq
  rw [ite_eq_right hq]
  simp only [Stamp.events,beq_self_eq_true,ite_true] at h
  exact h

set_option maxHeartbeats 1400000 in
theorem table_sound (b : BitRow bs w t) (ht : t < width) (hj : j < 128)
    (hx : ns[a]? = some (code X)) (hy : ns[j]? = some (code Y))
    (ha : Frame (maskSets p w)) (h : Basic40 (maskSets p w) {X,Y})
    (hs : (maskSets p w).card = 42) {entries : List (ℕ × Stamp)}
    (hc : agreeAll ns (full bs) (see p bs) entries) :
    ∀ e ∈ events entries, Blocks t a j e := by
  intro e he
  unfold events at he
  obtain ⟨⟨q,s⟩,hm,hE⟩ := List.mem_flatMap.mp he
  have hz : agrees ns (full bs) (see p bs) q s := List.all_eq_true.mp hc (q,s) hm
  change e ∈ s.events at hE
  rw [← stamp_same hz] at hE
  have hm' : e ∈ rosterEvents ns (full bs) (see p bs) [q] :=
    event_mem (ns:=ns) (e:=e) q (full bs) (see p bs) hE
  exact blocked b ht hj hx hy ha h hs [q] e hm'

def TableValid (ns : List ℕ) (p : ℕ) (bs : List Chunk)
    (es : List (ℕ × Stamp)) : Prop := agreeAll ns (full bs) (see p bs) es

theorem TableValid.append {es fs : List (ℕ × Stamp)}
    (he : TableValid ns p bs es) (hf : TableValid ns p bs fs) :
    TableValid ns p bs (es ++ fs) := by
  rw [TableValid,agreeAll,List.all_append,Bool.and_eq_true]
  exact ⟨he,hf⟩

end RankCompetition.NR01.Odd.Ten.Verify
