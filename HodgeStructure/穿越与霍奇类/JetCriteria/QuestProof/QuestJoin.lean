import QuestThin
import QuestScore

namespace Quest

theorem excludesTwo (i j k : Fin 19) (hij : i.val ≤ j.val) :
    ∃ t, violates 228 12 (2+12*i.val) (2+12*j.val) (1+12*k.val)
      (close 228 12 (2+12*i.val) (2+12*j.val) (1+12*k.val)) t = true := by
  apply Classical.byContradiction
  intro h
  have bad := fromTable thinBound i j k hij
    (2+12*i.val) (2+12*j.val) (1+12*k.val)
    (close 228 12 (2+12*i.val) (2+12*j.val) (1+12*k.val))
    rfl rfl rfl rfl (fun q => by contradiction)
    (fun t => by
      cases hh : violates 228 12 (2+12*i.val) (2+12*j.val) (1+12*k.val)
        (close 228 12 (2+12*i.val) (2+12*j.val) (1+12*k.val)) t with
      | false => rfl
      | true => exact False.elim (h ⟨t,hh⟩))
  simp [thin] at bad

theorem codeScore (a b c d f : Nat) (ha : a < 114) (hb : b < 114)
    (hc : c < 114) (hd : d < 114) :
    debit f (code a b c d) =
      total f - J f 6 - J f a - J f b - J f c - J f d := by
  unfold debit
  rw [show code a b c d % 128 = a by unfold code;omega,
      show code a b c d / 128 % 128 = b by unfold code;omega,
      show code a b c d / (128^2) % 128 = c by unfold code;omega,
      show code a b c d / (128^3) % 128 = d by unfold code;omega]

theorem normalized (i j k : Fin 19) (hij : i.val ≤ j.val)
    (a b c d r : Nat) (hr : r=1 ∨ r=2)
    (ha : a = 1+6*i.val) (hb : b = 1+6*j.val) (hc : c = r+6*k.val)
    (hd : d = close 114 6 a b c)
    (order : (r=1 → b ≤ c) ∧ (r≠1 → c ≤ d))
    (ok : ∀ t, violates 114 6 a b c d t = false) :
    code a b c d ∈ first++second := by
  have hm : code a b c d ∈ first++second := by
    apply List.mem_append.mpr
    rcases hr with rfl | rfl
    · exact .inl (fromTable firstBound i j k hij a b c d ha hb hc hd (fun _ => order) ok)
    exact .inr (fromTable secondBound i j k hij a b c d ha hb hc hd (fun _ => order) ok)
  exact hm

theorem testHigh (i j k : Fin 19) (hij : i.val ≤ j.val)
    (a b c d r : Nat) (hr : r=1 ∨ r=2)
    (ha : a = 1+6*i.val) (hb : b = 1+6*j.val) (hc : c = r+6*k.val)
    (hd : d = close 114 6 a b c)
    (order : (r=1 → b ≤ c) ∧ (r≠1 → c ≤ d))
    (ok : ∀ t, violates 114 6 a b c d t = false) :
    ∃ f, (∀ t, t < 114 → (J f t).natAbs ≤ 4096) ∧
       16384 ≤ total f - J f 6 - J f a - J f b - J f c - J f d := by
  have hm := normalized i j k hij a b c d r hr ha hb hc hd order ok
  obtain ⟨f,hf,hq,_⟩ := separator hm
  have hl : d < 114 := by rw [hd]; exact Nat.mod_lt _ (by decide)
  rw [codeScore a b c d f (by omega) (by omega) (by omega) hl] at hq
  exact ⟨f,hf,hq⟩

end Quest
