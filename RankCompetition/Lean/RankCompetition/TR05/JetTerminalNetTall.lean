module

public import RankCompetition.TR05.JetTerminalData

/-!
Read every delay in increasing order when there are at least as many
right coordinates as delays. The last left coordinate detects the mark.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.TR05.Jet.Terminal.Net

namespace Tall

variable {N u k L : ℕ}

def delay {u : ℕ} (l : Fin (u-1)) : ℕ := l.val + 1

def entry (N u : ℕ) (t : ℕ) (i : Fin k) : ℝ :=
  if (i.val = 0 ∧ t = 0) ∨ (0 < i.val ∧ i.val < u ∧ i.val + t = N-1) ∨
    (i.val = u ∧ t = N-1) then 1 else 0

def level : Index N u → ℕ
  | none => N
  | some (_,s) => s.val

def point (hu : 0 < u) (huk : u < k) (hun : u < N) (hl : N ≤ L) :
    Index N u → Fin k × Fin L
  | none => (⟨u,huk⟩,⟨N-1,by omega⟩)
  | some (none,s) => (⟨0,by omega⟩,Fin.castLE hl s)
  | some (some l,s) => (⟨l.val+1,by omega⟩,Fin.castLE hl s)

def rows (N u k L : ℕ) : Index N u → Fin k × Fin L → ℝ :=
  observed (delay (u:=u)) (entry N u) (fun j => if j.val < N then j.val else 0)

theorem diagonal (hu : 0 < u) (huk : u < k) (hun : u < N) (hl : N ≤ L)
    (p q : Index N u) (h : level p ≤ level q) :
    rows N u k L q (point hu huk hun hl p) = if q = p then 1 else 0 := by
  have he : N-1 < N := by omega
  rcases p with _ | ⟨a,s⟩
  · rcases q with _ | ⟨b,t⟩
    · simp [rows,observed,point,he,entry]
    · simp only [level] at h
      omega
  rcases q with _ | ⟨b,t⟩
  · cases a <;> simp [rows,observed,point,s.isLt,entry] <;> omega
  simp only [level] at h
  obtain ht | ht := h.lt_or_eq
  · have hne : t ≠ s := (show s < t from ht).ne'
    cases a <;> cases b <;>
      simp [rows,observed,point,s.isLt,ht.not_ge,hne]
  obtain rfl := Fin.ext ht
  cases a <;> cases b <;>
    simp [rows,observed,point,s.isLt,entry,delay,Fin.ext_iff] <;>
    (try split_ifs) <;> first | rfl | omega

theorem independent (hu : 0 < u) (huk : u < k) (hun : u < N) (hl : N ≤ L) :
    LinearIndependent ℝ (rows N u k L) := by
  rw [Fintype.linearIndependent_iff]
  intro f hf p
  generalize he : level p = n
  induction n using Nat.strong_induction_on generalizing p with
  | ind n ih =>
    have eq := congrFun hf (point hu huk hun hl p)
    rw [Finset.sum_apply,Finset.sum_eq_single p] at eq
    · simpa only [Pi.smul_apply,smul_eq_mul,diagonal hu huk hun hl p p le_rfl,
        ite_true,mul_one,Pi.zero_apply] using eq
    · intro q _ hq
      by_cases hh : level p ≤ level q
      · simp [diagonal hu huk hun hl p q hh,hq]
      · rw [ih (level q) (by omega) q rfl,zero_smul,Pi.zero_apply]
    · simp

end Tall

theorem tallRead {N u k L : ℕ} (hu : 0 < u) (huk : u < k) (hun : u < N)
    (hl : N ≤ L) : CanRead N u k L := by
  refine ⟨Tall.delay (u:=u),Tall.entry N u,fun j => if j.val < N then j.val else 0,?_,?_,?_,
    Tall.independent hu huk hun hl⟩
  · intro i j hij
    unfold Tall.delay at hij
    exact Fin.ext (by omega)
  · intro i
    unfold Tall.delay
    omega
  · intro i
    dsimp only
    split_ifs <;> omega

end RankCompetition.TR05.Jet.Terminal.Net
