import QuestRow00
import QuestRow01
import QuestRow02
import QuestRow03
import QuestRow04
import QuestRow05
import QuestRow06
import QuestRow07
import QuestRow08
import QuestRow09
import QuestRow10
import QuestRow11
import QuestRow12
import QuestRow13
import QuestRow14
import QuestRow15

namespace Quest

theorem group227 (a : Nat) (h : 1 ≤ a ∧ a < 57) : proven 1 227 a := by
  rcases Nat.lt_or_ge a 7 with q | q
  · exact proved00 a (by omega)
  rcases Nat.lt_or_ge a 13 with q | q
  · exact proved01 a (by omega)
  rcases Nat.lt_or_ge a 19 with q | q
  · exact proved02 a (by omega)
  rcases Nat.lt_or_ge a 25 with q | q
  · exact proved03 a (by omega)
  rcases Nat.lt_or_ge a 33 with q | q
  · exact proved04 a (by omega)
  exact proved05 a (by omega)

theorem group341 (a : Nat) (h : 2 ≤ a ∧ a < 86) : proven 1 341 a := by
  rcases Nat.lt_or_ge a 64 with q | q
  · exact proved06 a (by omega)
  exact proved07 a (by omega)

theorem group226 (a : Nat) (h : 1 ≤ a ∧ a < 57) : proven 2 226 a := by
  rcases Nat.lt_or_ge a 7 with q | q
  · exact proved08 a (by omega)
  rcases Nat.lt_or_ge a 13 with q | q
  · exact proved09 a (by omega)
  rcases Nat.lt_or_ge a 19 with q | q
  · exact proved10 a (by omega)
  rcases Nat.lt_or_ge a 25 with q | q
  · exact proved11 a (by omega)
  rcases Nat.lt_or_ge a 33 with q | q
  · exact proved12 a (by omega)
  exact proved13 a (by omega)

theorem group340 (a : Nat) (h : 1 ≤ a ∧ a < 86) : proven 2 340 a := by
  rcases Nat.lt_or_ge a 63 with q | q
  · exact proved14 a (by omega)
  exact proved15 a (by omega)

theorem rows {v n a : Nat} (hv : v=1 ∨ v=2)
    (hn : n+v=228 ∨ n+v=342) (ha : 0<a)
    (hl : n ≤ a+339) (hu : 4*a ≤ n) : proven v n a := by
  rcases hv with rfl | rfl
  · rcases hn with h | h
    · rw [show n=227 by omega];exact group227 a (by omega)
    rw [show n=341 by omega];exact group341 a (by omega)
  rcases hn with h | h
  · rw [show n=226 by omega];exact group226 a (by omega)
  rw [show n=340 by omega];exact group340 a (by omega)

theorem lowMask {v a b c d : Nat} (hv : v=1 ∨ v=2)
    (ha : 0<a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hd : d < 114)
    (hs : v+a+b+c+d=228 ∨ v+a+b+c+d=342)
    (q : quality v + quality a + quality b + quality c + quality d = 13)
    (ok : ∀ t, violates 114 v a b c d t = false) :
    hit (fun j => 570-(v*j%114+a*j%114+b*j%114+c*j%114+d*j%114)) = false := by
  let n := a+b+c+d
  obtain ⟨keys,good⟩ := rows (n:=n) hv (by unfold n;omega)
    ha (by unfold n;omega) (by unfold n;omega)
  let j : Fin (spanB n a) := ⟨b-startB n a,by unfold spanB startB n;omega⟩
  have hj : startB n a + j.val = b := by
    change startB n a + (b - startB n a) = b
    unfold startB n
    omega
  have hh := good j
  rw [hj] at hh
  let i : Fin (spanC n a b) := ⟨c-startC n a b,by unfold spanC startC n;omega⟩
  have hi : startC n a b + i.val = c := by
    change startC n a b + (c - startC n a b) = c
    unfold startC n
    omega
  have eq : n-a-b-c=d := by unfold n;omega
  have m := hh i
  dsimp only at m
  rw [hi,eq] at m
  simpa only [run,ok,q,bne_self_eq_false,Bool.false_or,Bool.not_eq_true'] using m


set_option maxHeartbeats 4000000

theorem four {x u v a b c d : Nat} (hh : x ∈ first++second)
    (hu : u ∈ unitList) (hv : v=1 ∨ v=2)
    (ha : 0<a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hd : d < 114)
    (hs : v+a+b+c+d=228 ∨ v+a+b+c+d=342)
    (q : quality v + quality a + quality b + quality c + quality d = 13)
    (ok : ∀ t, violates 114 v a b c d t = false)
    (balance : ∀ t ∈ unitList, ageSum (6+128*x) (t*u) + (v*t%114+a*t%114+b*t%114+c*t%114+d*t%114) = 570) :
    special x = true := by
  have h := List.all_eq_true.mp firstMasks x hh
  unfold firstTest at h
  dsimp only at h
  rw [Bool.and_eq_true,Bool.or_eq_true] at h
  rcases h.2 with he | he
  · exact he
  have wh := List.all_eq_true.mp he u hu
  have k := lowMask hv ha hab hbc hcd hd hs q ok
  have eq : ∀ j ∈ unitList, 570-(v*j%114+a*j%114+b*j%114+c*j%114+d*j%114) =
      ageSum (6+128*x) (j*u) := by
    intro j hj
    have := balance j hj
    omega
  have ext : ∀ (l : List Nat) (f g : Nat → Nat), (∀ j ∈ l, f j = g j) →
      l.foldr (fun i z => (if f i ≤ 228 then 1 else 0)+2*z) 0 =
      l.foldr (fun i z => (if g i ≤ 228 then 1 else 0)+2*z) 0 := by
    intro l f g hl
    induction l with
    | nil => rfl
    | cons t ts ih =>
      rw [List.foldr_cons,List.foldr_cons,hl t (by simp),ih (fun j hj => hl j (by simp [hj]))]
  have go : ∀ (f g : Nat → Nat), (∀ j ∈ unitList, f j = g j) → hit f = hit g := by
    intro f g hfg
    have ee : signature f = signature g := ext unitList f g hfg
    unfold hit
    rw [ee]
  have hx := go (fun j => 570-(v*j%114+a*j%114+b*j%114+c*j%114+d*j%114))
    (fun j => ageSum (6+128*x) (j*u)) eq
  exact False.elim ((by decide : true ≠ false) (wh.symm.trans (hx.symm.trans k)))

end Quest
