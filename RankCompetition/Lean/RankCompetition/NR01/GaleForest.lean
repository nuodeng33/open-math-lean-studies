module

public import RankCompetition.NR01.GaleCache

/-!
Separate a finite verification into small subtrees. Every listed task is proved independently, and the residual check may use it only by matching all five coordinates.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Gale

structure Task where
  depth : ℕ
  state : Node

def Task.matches (t : Task) (d : ℕ) (s : Node) : Bool :=
  t.depth == d && t.state.last == s.last && t.state.live == s.live &&
    t.state.seen == s.seen && t.state.twice == s.twice

theorem Task.eq {t : Task} {d : ℕ} {s : Node} (h : t.matches d s) : t = ⟨d,s⟩ := by
  rcases t with ⟨u,⟨a,b,c,g⟩⟩
  rcases s with ⟨p,q,r,k⟩
  simp [Task.matches] at h
  simp_all

def batch (p : Engine) (ts : List Task) :=
  ts.all fun t => tree p t.depth t.state

def Ready (p : Engine) (ts : List Task) :=
  ∀ t ∈ ts, tree p t.depth t.state = true

theorem ready {p : Engine} {ts : List Task} (h : batch p ts) : Ready p ts :=
  List.all_eq_true.mp h

theorem Ready.join {p : Engine} {ts us : List Task} (ht : Ready p ts) (hu : Ready p us) :
    Ready p (ts ++ us) := by
  intro t h
  exact (List.mem_append.mp h).elim (ht t) (hu t)

def reduce (p : Engine) (ts : List Task) : ℕ → Node → Bool
  | 0, _ => false
  | d+1, s =>
    ts.any (fun t => t.matches (d+1) s) ||
      let z := trim p.event s d
      let a := draw p z
      every (fun j => reduce p ts d (advance p.event z a j)) 32 (room z a d)

theorem every_mono {P Q : ℕ → Bool} {fuel z : ℕ} (h : every P fuel z)
    (hk : ∀ i, P i → Q i) : every Q fuel z := by
  induction fuel generalizing z with
  | zero => exact h
  | succ n ih =>
    rw [every] at h ⊢
    split
    · rfl
    · split at h
      · contradiction
      exact Bool.and_eq_true_iff.mpr ⟨hk _ (Bool.and_eq_true_iff.mp h).1,
        ih (Bool.and_eq_true_iff.mp h).2⟩

theorem Ready.solved {p : Engine} {ts : List Task} (hp : Ready p ts)
    {d : ℕ} {s : Node} (h : reduce p ts d s) : tree p d s := by
  induction d generalizing s with
  | zero => simp [reduce] at h
  | succ d ih =>
    rw [reduce,Bool.or_eq_true] at h
    rcases h with h|h
    · obtain ⟨t,ht,he⟩ := List.any_eq_true.mp h
      rw [Task.eq he] at ht
      exact hp _ ht
    rw [tree]
    exact every_mono h (fun _ hx => ih hx)

def allRoots (p : Engine) (ts : List Task) (n : ℕ) :=
  (List.range n).all fun i => reduce p ts 24 (beginAt n i)

theorem finish_roots {e : Table} {ts : List Task} {n : ℕ}
    (h : Ready (build e) ts) (hv : allRoots (build e) ts n) : NoChain e n := by
  refine exclude (build_ok e) ?_
  intro i hi
  exact h.solved (List.all_eq_true.mp hv i (List.mem_range.mpr hi))

end RankCompetition.NR01.Gale
