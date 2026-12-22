module

public import Histories.Depth

/-! Exhaustive enumeration of the labelled strict histories ending at 32. -/

@[expose] public section

namespace MultiplicationBudget.Histories
open Polynomial MultiplicationBudget.Normal Symbolic
noncomputable section


def terminal : Degrees → History → ℕ
  | ds, [] => peak ds
  | ds, (a,b)::h => terminal (extendDegrees ds a b) h

def Upper (ds : Degrees) := ∀ k ∈ ds, k ≤ peak ds

@[simp] theorem peak_next (ds : Degrees) (a b : ℕ) :
    peak (extendDegrees ds a b) = a+b := by simp [peak,extendDegrees]

variable {ds : Degrees} {a b n : ℕ} {h : History}

theorem Growing.upper (s : Growing ds a b) (hd : Upper ds) :
    Upper (extendDegrees ds a b) := by
  intro k hk
  rw [peak_next]
  rcases List.mem_append.mp hk with h|h
  · exact (hd k h).trans s.2.2.2.2.le
  · exact (List.mem_singleton.mp h).le

theorem Strict.range (s : Strict ds h) (hd : Upper ds) :
    peak ds ≤ terminal ds h ∧ terminal ds h ≤ 2^h.length * peak ds := by
  induction h generalizing ds with
  | nil => simp [terminal]
  | cons t h ih =>
    rcases t with ⟨a,b⟩
    rw [Strict] at s
    obtain ⟨lo,hi⟩ := ih s.2 (s.1.upper hd)
    rw [peak_next] at lo hi
    rw [terminal,List.length_cons,pow_succ,mul_assoc]
    have ha := hd a s.1.2.2.1
    have hb := hd b s.1.2.2.2.1
    exact ⟨s.1.2.2.2.2.le.trans lo,hi.trans (Nat.mul_le_mul_left _ (by omega))⟩

/-- Endpoints are pruned only by strict growth and the doubling bound. -/
def schedules : ℕ → Degrees → List History
  | 0, ds => if peak ds=32 then [[]] else []
  | n+1, ds =>
    (ds ×ˢ ds).flatMap fun t =>
      if 0<t.1 ∧ t.1≤t.2 ∧ peak ds<t.1+t.2 ∧ t.1+t.2≤32 ∧ 32≤2^n*(t.1+t.2)
      then (schedules n (extendDegrees ds t.1 t.2)).map (List.cons t)
      else []

theorem schedules_iff (hd : Upper ds) :
    h ∈ schedules n ds ↔ h.length=n ∧ Strict ds h ∧ terminal ds h=32 := by
  induction n generalizing ds h with
  | zero =>
    cases h <;> simp [schedules,Strict,terminal]
  | succ n ih =>
    rw [schedules,List.mem_flatMap]
    constructor
    · rintro ⟨⟨a,b⟩,mem,found⟩
      obtain ⟨ha,hb⟩ := List.mem_product.mp mem
      dsimp only at found
      split at found
      next good =>
        obtain ⟨k,hk,rfl⟩ := List.mem_map.mp found
        have s : Growing ds a b := ⟨good.1,good.2.1,ha,hb,good.2.2.1⟩
        obtain ⟨len,st,en⟩ := (ih (s.upper hd)).mp hk
        rw [List.length_cons,Strict,terminal,len]
        exact ⟨rfl,⟨s,st⟩,en⟩
      next => contradiction
    · rintro ⟨hlen,st,en⟩
      obtain _|⟨⟨a,b⟩,h⟩ := h
      · simp at hlen
      rw [Strict] at st
      rw [terminal] at en
      have len := Nat.succ.inj hlen
      obtain ⟨lo,hi⟩ := st.2.range (st.1.upper hd)
      rw [peak_next,len,en] at hi
      rw [peak_next,en] at lo
      refine ⟨(a,b),List.mem_product.mpr ⟨st.1.2.2.1,st.1.2.2.2.1⟩,?_⟩
      dsimp only
      rw [ite_eq_left ⟨st.1.1,st.1.2.1,st.1.2.2.2.2,lo,hi⟩]
      exact List.mem_map.mpr ⟨h,(ih (st.1.upper hd)).mpr ⟨len,st.2,en⟩,rfl⟩

def catalogue := schedules 6 [0,1]

theorem catalogue_iff :
    h ∈ catalogue ↔ h.length=6 ∧ Strict [0,1] h ∧ terminal [0,1] h=32 :=
  schedules_iff (by simp [Upper,peak])

def stripTest (h : History) : Prop :=
  h.take 3=doubles 1 3 ∧ depth octDegrees octLevels (h.drop 3) ≤ 4

instance (h : History) : Decidable (stripTest h) := by unfold stripTest; infer_instance

def bound (h : History) :=
  if stripTest h then min 32 (price [0,1] h) else price [0,1] h

theorem catalogue_bound (hh : h ∈ catalogue) : Covered (bound h) (Tagged h) := by
  have st := (catalogue_iff.mp hh).2.1
  have raw : Covered (price [0,1] h) (Tagged h) := (strict_bound st).mono (fun _ hp => hp.1)
  unfold bound
  split
  next htest =>
    rcases le_total (price [0,1] h) 32 with he|he
    · rw [min_eq_right he]; exact raw
    rw [min_eq_left he]
    have eq : doubles 1 3 ++ h.drop 3 = h := by rw [←htest.1,List.take_append_drop]
    have hs : Strict octDegrees (h.drop 3) := by
      have s : Strict [0,1] (doubles 1 3 ++ h.drop 3) := eq ▸ st
      exact s.2.2.2
    exact strip_cover.mono (fun p hp => strip_suffix hs htest.2
      (show Reaches (inputs ℝ) (doubles 1 3 ++ h.drop 3) p from by rw [eq]; exact hp.1))
  next => exact raw

end
end MultiplicationBudget.Histories
