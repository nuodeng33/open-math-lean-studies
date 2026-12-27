module

public import RankCompetition.NR01.GaleSweepMachine

/-!
Subtrees are checked independently. To use one at a branch, the verifier compares the full state, including the word and remaining depth.
-/

@[expose] public section
set_option autoImplicit false

namespace RankCompetition.NR01.Gale.Sweep.Raw

structure Job where
  fuel : ℕ
  state : State

def matchesState (s z : State) : Bool :=
  s.last == z.last && s.start == z.start && s.word == z.word &&
  s.live == z.live && s.one == z.one && s.two == z.two && s.three == z.three

theorem matchesState_eq {s z : State} (h : matchesState s z) : s = z := by
  cases s
  cases z
  simp [matchesState] at h
  simp_all

def decode (q : ℕ) : Job :=
  let rep := ((1 <<< (195*32))-1) / ((1 <<< 195)-1)
  ⟨q%32, (q >>> 5)%32, (q >>> 10)%32, (rep * ((q >>> 15)%2^32)) &&& bank,
    (q >>> 47)%2^192, (q >>> 239)%2^192, (q >>> 431)%2^192, q >>> 623⟩

def member (d : ℕ) (s : State) (q : ℕ) :=
  let u := decode q
  u.fuel == d && matchesState s u.state

def reduce (p : Plan) (ns : List ℕ) : ℕ → State → Bool
  | 0, _ => false
  | h+1, s => ns.any (member (h+1) s) || expand p (29-h) s (reduce p ns h)

def jobs (p : Plan) (qs : List ℕ) : Bool :=
  qs.all fun q => let u := decode q; run p u.fuel u.state

def Ready (p : Plan) (qs : List ℕ) : Prop :=
  ∀ q ∈ qs, run p (decode q).fuel (decode q).state = true

theorem ready {p : Plan} {qs : List ℕ} (h : jobs p qs) : Ready p qs :=
  List.all_eq_true.mp h

theorem Ready.join {p : Plan} {qs us : List ℕ} (ha : Ready p qs)
    (hb : Ready p us) : Ready p (qs ++ us) := by
  intro q h
  exact (List.mem_append.mp h).elim (ha q) (hb q)

theorem five_mono {a b : ℕ → Bool} (h : five a) (hx : ∀ k, a k → b k) : five b := by
  simp only [five,Bool.and_eq_true] at *
  exact ⟨⟨⟨⟨hx _ h.1.1.1.1,hx _ h.1.1.1.2⟩,hx _ h.1.1.2⟩,hx _ h.1.2⟩,hx _ h.2⟩

theorem expand_mono {p : Plan} {t : ℕ} {s : State} {a b : State → Bool}
    (h : expand p t s a) (hx : ∀ z, a z → b z) : expand p t s b := by
  rw [expand,Bool.and_eq_true] at h ⊢
  refine ⟨h.1,five_mono h.2 ?_⟩
  intro k hk
  rw [tryStep,Bool.or_eq_true] at hk ⊢
  exact hk.imp_right (hx _)

theorem Ready.solved {p : Plan} {qs : List ℕ} {d : ℕ} {s : State}
    (hs : Ready p qs) (h : reduce p qs d s) : run p d s := by
  induction d generalizing s with
  | zero => exact h
  | succ d ih =>
    rw [reduce,Bool.or_eq_true] at h
    rcases h with h|h
    · obtain ⟨q,hq,he⟩ := List.any_eq_true.mp h
      simp only [member,Bool.and_eq_true,beq_iff_eq] at he
      rw [matchesState_eq he.2,← he.1]
      exact hs q hq
    rw [run]
    exact expand_mono h (fun _ ha => ih ha)

end RankCompetition.NR01.Gale.Sweep.Raw
