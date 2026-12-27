module

public import RankCompetition.NR01.GaleTenSextet
public import RankCompetition.NR01.GaleTenCarry
public import RankCompetition.NR01.GaleTenCover
public import RankCompetition.NR01.GaleTenResidue

/-!
# Angle rows and soundness of the replay
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Ten.Forty.Check

open Nine Verify Gale.Bits
set_option maxHeartbeats 1800000

def amount (u : Face → Fin 40) (a b : ℕ) := gap (u (face a)) (u (face b))

def distance (u : Face → Fin 40) (v t : ℕ) := amount u (first v t) (last v t)

def Realized (u : Face → Fin 40) (v : ℕ) : Prop :=
  ∃ j < rows (hot v), ∀ t < 15, get 22 (col t) j = 2^(distance u v t)

theorem bound (i j : Fin 40) : gap i j < 21 := by
  rw [gap,Fin.val_sub,Fin.val_sub]
  omega

theorem sides (t : ℕ) (ht : t < 15) : left t < 6 ∧ right t < 6 := by
  interval_cases t <;> decide

private theorem gap_eq_dist (i j : Fin 40) : gap i j = dist i.val j.val := by
  rw [gap,Fin.val_sub,Fin.val_sub,dist]
  omega

private theorem checked {p q r s : ℕ} (h : triple p q r s)
    (hp : p = 2 ∨ 4 ≤ p ∧ p ≤ 21) : certify p q r s := by
  have ht : incidence 0 q 1 r p s := valid_triple h
  obtain ⟨hs,hr,hq,hl,_⟩ := h
  have he := List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp (swept hl) r (List.mem_range.mpr hq)) s
    (List.mem_range.mpr hr)) p (List.mem_range.mpr hs)
  simpa [hp,ht] using he

private theorem permute {a b c X Y Z : Face}
    (ne : a ≠ b ∧ a ≠ c ∧ b ≠ c)
    (h : ({a,b,c} : Family) = {X,Y,Z}) :
    (a = X ∧ b = Y ∧ c = Z) ∨ (a = X ∧ b = Z ∧ c = Y) ∨
    (a = Y ∧ b = X ∧ c = Z) ∨ (a = Y ∧ b = Z ∧ c = X) ∨
    (a = Z ∧ b = X ∧ c = Y) ∨ (a = Z ∧ b = Y ∧ c = X) := by
  have ha : a ∈ ({X,Y,Z} : Family) := by rw [← h]; simp
  have hb : b ∈ ({X,Y,Z} : Family) := by rw [← h]; simp
  have hc : c ∈ ({X,Y,Z} : Family) := by rw [← h]; simp
  clear h
  simp only [mem_insert,mem_singleton] at ha hb hc
  rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl <;> rcases hc with rfl|rfl|rfl <;>
    simp_all

namespace Direction
variable {A H : Family} {u : Face → Fin 40} {v : ℕ}
variable (D : Direction A H u v)

def along (i a b : ℕ) : Prop :=
  (D.data.g (cell v i)).val = a ∧ (D.data.g (cell v (i+3))).val = b

private theorem along_of {i a b : ℕ} {X : Face} (hi : i < 3)
    (he : cell v i = X) (ha : (D.data.g X).val = a)
    (hb : through A D.data.g X D.k b) : D.along i a b := by
  subst X
  exact ⟨ha,hb _ (mem_sdiff.mp (D.marked (i+3) (by omega))).1 (D.axis i hi)⟩

private theorem row {i a b c e f g : ℕ} {d : Bool} (h : supports d i a b c e f g)
    (hd : d → hot v) (ha : D.along 0 a e) (hb : D.along 1 b f) (hc : D.along 2 c g) :
    Realized u v := by
  have hv (z : ℕ) (hz : z < 6) :
      (D.data.g (cell v z)).val = seq a b c e f g z := by
    interval_cases z
    · exact ha.1
    · exact hb.1
    · exact hc.1
    · exact ha.2
    · exact hb.2
    · exact hc.2
  obtain ⟨hi,ht⟩ := Bool.and_eq_true_iff.mp h
  have hbnd : rows d ≤ rows (hot v) := by
    cases d
    · cases hot v <;> decide
    rw [hd rfl]
  refine ⟨i,(of_decide_eq_true hi).trans_le hbnd,?_⟩
  intro t hu
  have hp := beq_iff_eq.mp (List.all_eq_true.mp ht t (List.mem_range.mpr hu))
  change get 22 (col t) i = 2^(gap (u (cell v (left t))) (u (cell v (right t))))
  rw [D.data.gap_eq,gap_eq_dist,hv _ (sides t hu).1,hv _ (sides t hu).2]
  change (col t >>> (22*i)) % 4194304 = _
  simpa only [Nat.shiftLeft_eq,one_mul] using hp

include D in
theorem realized : Realized u v := by
  obtain ⟨q,r,s,h,hq,hr,hs⟩ := D.data.directions _ D.visible
  have Hx (i : ℕ) (hi : i < 3) (he : cell v i = D.data.X) :=
    D.along_of hi he D.data.first hq
  have Hy (i : ℕ) (hi : i < 3) (he : cell v i = D.data.Y) :=
    D.along_of hi he D.data.second hr
  have Hz (i : ℕ) (hi : i < 3) (he : cell v i = D.data.Z) :=
    D.along_of hi he D.data.last hs
  have hh (hp : D.data.p ≠ 2) := (D.data.shape.resolve_left hp).2.2
  have hcheck := checked h (D.data.shape.imp_right fun t => ⟨t.1,t.2.1⟩)
  simp only [certify,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne] at hcheck
  obtain ⟨⟨h₀,h₁⟩,hextra⟩ := hcheck
  have f (ha : cell v 0 = D.data.X) (hp : (D.data.p != 2) = true) : hot v :=
    D.first (ha.symm ▸ hh (bne_iff_ne.mp hp))
  have g (hb : cell v 1 = D.data.X) : ¬ D.data.p ≠ 2 :=
    fun hp => D.second (hb.symm ▸ hh hp)
  have k (hc : cell v 2 = D.data.X) : ¬ D.data.p ≠ 2 :=
    fun hp => D.third (hc.symm ▸ hh hp)
  have le : false = true → hot v := by simp
  rcases permute D.distinct (D.centers.symm.trans D.data.centers) with
    ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩
  · exact D.row h₀ (f a) (Hx 0 (by decide) a) (Hy 1 (by decide) b) (Hz 2 (by decide) c)
  · exact D.row h₁ (f a) (Hx 0 (by decide) a) (Hz 1 (by decide) b) (Hy 2 (by decide) c)
  · exact D.row (hextra.resolve_left (g b)).1.1.1 le
      (Hy 0 (by decide) a) (Hx 1 (by decide) b) (Hz 2 (by decide) c)
  · exact D.row (hextra.resolve_left (k c)).1.1.2 le
      (Hy 0 (by decide) a) (Hz 1 (by decide) b) (Hx 2 (by decide) c)
  · exact D.row (hextra.resolve_left (g b)).1.2 le
      (Hz 0 (by decide) a) (Hx 1 (by decide) b) (Hy 2 (by decide) c)
  exact D.row (hextra.resolve_left (k c)).2 le
    (Hz 0 (by decide) a) (Hy 1 (by decide) b) (Hx 2 (by decide) c)

end Direction

end RankCompetition.NR01.Odd.Ten.Forty.Check

namespace RankCompetition.NR01.Odd.Ten.Forty.Check

open Gale.Bits
set_option maxHeartbeats 1000000

structure Sound (u : Face → Fin 40) (c : Context) : Prop where
  branch : amount u (atSlot c.split 0) (atSlot c.split 1) = c.d
  admissible : ∀ i < c.n, Realized u (view c.q i)
  separated : ∀ i < c.n, ∀ t < 15,
    remote c.x c.y (first (view c.q i) t) (last (view c.q i) t) →
    distance u (view c.q i) t ≠ 1

def Holds (u : Face → Fin 40) (c : Context) (i : ℕ) : Prop :=
  let r := step c.z i
  (values r).testBit (distance u (dir c.q r) (place r)) = true

theorem same_amount {a b x y : ℕ} (h : same a b x y) (u : Face → Fin 40) :
    amount u a b = amount u x y := by
  simp only [same,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rfl
  exact min_comm _ _

theorem low_false {m d : ℕ} (hd : d < 21) (h : m.testBit d) :
    (low ^^^ m).testBit d = false := by
  change ((2^21 - 1 : ℕ) ^^^ m).testBit d = false
  rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,h,decide_eq_true hd]
  rfl

theorem values_bound (r : ℕ) : values r < 2^22 :=
  (Nat.mod_lt _ (by decide : 0 < 2097152)).trans (by decide)

namespace Sound
variable {u : Face → Fin 40} {c : Context} (L : Sound u c)

include L

private theorem ex_bound (ref : ℕ) : exclude c ref < 2^22 := by
  rw [exclude]
  split
  · decide
  split
  · apply Nat.xor_lt_two_pow (by decide)
    rw [Nat.shiftLeft_eq,one_mul,← L.branch]
    exact Nat.pow_lt_pow_right (by decide) ((bound _ _).trans (by decide : 21 < 22))
  exact Nat.xor_lt_two_pow (by decide) (values_bound _)

private theorem no_gap {i l t ref : ℕ} (hl : l < c.n) (ht : t < 15)
    (past : ∀ j < i, Holds u c j)
    (h : link c i (first (view c.q l) t) (last (view c.q l) t) ref) :
    (exclude c ref).testBit (distance u (view c.q l) t) = false := by
  have hlt : distance u (view c.q l) t < 21 := bound _ _
  by_cases he : ref = 255
  · subst ref
    have hn := L.separated l hl t ht h
    change (2^1 : ℕ).testBit (distance u (view c.q l) t) = false
    rw [Nat.testBit_two_pow,decide_eq_false (Ne.symm hn)]
  rw [exclude,ite_eq_right he]
  rw [link,ite_eq_right he] at h
  by_cases he' : ref = 254
  · rw [ite_eq_left he']
    rw [ite_eq_left he'] at h
    apply low_false hlt
    rw [distance,same_amount h,L.branch,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow]
    exact decide_eq_true rfl
  rw [ite_eq_right he']
  rw [ite_eq_right he'] at h
  obtain ⟨hi,heq⟩ := Bool.and_eq_true_iff.mp h
  apply low_false hlt
  rw [distance,same_amount heq]
  exact past ref (of_decide_eq_true hi)

private theorem justified_holds {i : ℕ} (past : ∀ j < i, Holds u c j)
    (h : justified c i) : Holds u c i := by
  let r := step c.z i
  let v := dir c.q r
  let ls := (List.range (deps r)).map (premise r)
  simp only [justified,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hl,ht⟩,hs⟩,hh⟩ := h
  obtain ⟨j,hj,hc⟩ := L.admissible _ hl
  by_contra hn
  have hv : (values r).testBit (distance u v (place r)) = false :=
    Bool.eq_false_iff.mpr hn
  have hm : get 22 (markRows (place r) (values r)) j = 0 :=
    mark_zero hj (hc _ ht) (values_bound r) hv
  have hh' : get 22 (Verify.anyBit ls (bad c)) j = 0 := by
    apply get_zeros
    intro b hb
    have hb' := List.all_eq_true.mp hs b hb
    obtain ⟨ht',hg⟩ := Bool.and_eq_true_iff.mp hb'
    have hn' := L.no_gap hl (of_decide_eq_true ht') past hg
    exact mark_zero hj (hc _ (of_decide_eq_true ht')) (L.ex_bound _) hn'
  have hz : get 22 (markRows (place r) (values r) ||| Verify.anyBit ls (bad c)) j = 0 := by
    rw [get_or,hm,hh']
    rfl
  exact covered_false hj hz hh

theorem rejects {n : ℕ} (h : deduction c n) : False := by
  simp only [deduction,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  obtain ⟨⟨hn,ha⟩,hz⟩ := h
  have good (i : ℕ) (hi : i < n) : Holds u c i := by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      exact L.justified_holds (fun j hj => ih j hj (hj.trans hi))
        (List.all_eq_true.mp ha i (List.mem_range.mpr hi))
  have he := good (n-1) (by omega)
  simp [Holds,hz] at he

end Sound

end RankCompetition.NR01.Odd.Ten.Forty.Check

namespace RankCompetition.NR01.Odd.Ten.Forty.Check

open Nine
set_option maxHeartbeats 1000000

variable {p w n q h z : ℕ} {x y : Face} {u : Face → Fin 40}

theorem no_run (E : Evidence (maskSets p w) {x,y} u)
    (t : run p w (code x) (code y) n q h z) : False := by
  obtain ⟨ht,hd⟩ := Bool.and_eq_true_iff.mp t
  have dirs (i : ℕ) (hi : i < n) :
      Nonempty (Direction (maskSets p w) {x,y} u (view q i)) :=
    direction (cell_names E.pure) E (List.all_eq_true.mp ht _ (List.mem_range.mpr hi))
  let d := amount u (atSlot h 0) (atSlot h 1)
  have hd' : proof (code x) (code y) n q h z d := by
    by_cases he : h = 0
    · have h0 : d = 0 := by
        change gap (u (face (atSlot h 0))) (u (face (atSlot h 1))) = 0
        rw [he]
        change gap (u (face 0)) (u (face 0)) = 0
        simp [gap]
      rw [h0]
      rwa [ite_eq_left he] at hd
    rw [ite_eq_right he] at hd
    exact List.all_eq_true.mp hd d (List.mem_range.mpr (bound _ _))
  let b := branch z d
  let c : Context := ⟨code x,code y,n,q,h,d,b >>> 8⟩
  have hs : Sound u c := by
    refine ⟨rfl,?_,?_⟩
    · intro i hi
      obtain ⟨D⟩ := dirs i hi
      exact D.realized
    intro i hi t ht hu he
    obtain ⟨D⟩ := dirs i hi
    let v := view q i
    change remote (code x) (code y) (atSlot v (left t)) (atSlot v (right t)) at hu
    rw [← cell_code,← cell_code,remote_iff] at hu
    rcases E.adjacent _ (D.marked _ (sides _ ht).1) _ (D.marked _ (sides _ ht).2) he with
      had|⟨hf,hg⟩
    · exact hu.1 had
    exact hu.2.elim (fun a => a hf) (fun a => a hg)
  exact hs.rejects (n:=b%256) hd'

theorem no_key {a : ℕ} (E : Evidence (maskSets p w) {x,y} u) (hw : w < 2^30)
    (t : accepts (key p w (code x) (code y)) a) : False := by
  have hx : code x < 1024 := code_lt x
  have hy : code y < 1024 := code_lt y
  let k := key p w (code x) (code y)
  have hp : k >>> 50 = p := by rw [Nat.shiftRight_eq_div_pow]; unfold k key; omega
  have h₀ : (k >>> 20) % 2^30 = w := by rw [Nat.shiftRight_eq_div_pow]; unfold k key; omega
  have h₁ : (k >>> 10) % 1024 = code x := by rw [Nat.shiftRight_eq_div_pow]; unfold k key; omega
  have h₂ : k % 1024 = code y := by unfold k key; omega
  change accepts k a = true at t
  simp only [accepts,hp,h₀,h₁,h₂] at t
  exact no_run E t

end RankCompetition.NR01.Odd.Ten.Forty.Check
