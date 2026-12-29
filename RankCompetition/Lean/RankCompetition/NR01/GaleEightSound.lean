module

public import RankCompetition.NR01.GaleEightAgree
public import RankCompetition.NR01.GaleEightFind

/-! A successful search forces every possible prefix to pass the final
test. This statement also applies to tests split by both starting indices. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Gale.Small

namespace Path

variable {e : Table} {f : ℕ → ℕ} {s : Run.Frame} {b : Run.Board}
  {t i d v j k : ℕ} {done : ℕ → Bool}

def FirstStep (b : Run.Board) (v d : ℕ) (done : ℕ → Bool) :=
  ∀ i < v-(d+1), ∀ j < 32, (Run.start v i).live.testBit j →
    Run.choose b (Run.start v i) d (Run.search b done d) j

theorem firstStep (h : Run.roots b v (d+1) done) : FirstStep b v d done := by
  intro i hi j _ hj
  have ht := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  rw [Run.search] at ht
  exact scan_true ht hj

def Band (b : Run.Board) (v d : ℕ) (done : ℕ → Bool) (a k : ℕ) : Prop :=
  ∀ r, a ≤ r → r < k → Run.branch b v d done r

theorem band {a q : ℕ} (h : Run.band b v d done a q) :
    Band b v d done a (a+q) := by
  intro r ha hr
  exact List.all_eq_true.mp h r (List.mem_range'.mpr ⟨r-a,by omega,by omega⟩)

theorem Band.join {a k l : ℕ} (h : Band b v d done a k) (g : Band b v d done k l) :
    Band b v d done a l := by
  intro r ha hr
  by_cases hk : r < k
  · exact h r ha hk
  exact g r (by omega) hr

theorem Band.start (h : Band b v d done 0 (32*(v-(d+1)))) :
    FirstStep b v d done := by
  intro i hi j hj hu
  have ht := h (32*i+j) (by omega) (by omega)
  simpa only [Run.branch,show (32*i+j)/32=i by omega,show (32*i+j)%32=j by omega,
    hu,Bool.not_true,Bool.false_or] using ht

def Written (f : ℕ → ℕ) (i w : ℕ) := ∀ a ≤ i, Run.read w (i-a) = f a

variable (c : Route e t f) (hf : ∀ i ≤ t, f i < v) (h : agrees b e v)

include c hf h

theorem proceed (u : Stage e t f i (view s)) (hd : d+1+i = t)
    (hw : Written f i s.word)
    (hc : Run.choose b s d (Run.search b done d) (f (i+1))) :
    let y := step b s (f (i+1))
    Stage e t f (i+1) (view y) ∧ Written f (i+1) y.word ∧ Run.search b done d y := by
  have hi : s.last < v := by
    change (view s).last < v
    rw [u.now]
    exact hf _ (by omega)
  have hj := hf (i+1) (by omega)
  have hl := c.low (i+1) (by omega)
  refine ⟨?_,?_,?_⟩
  · rw [step_eq h hi hj]
    exact next c u
  · intro a ha
    change Run.read ((s.word <<< 5) ||| f (i+1)) (i+1-a) = f a
    by_cases he : a = i+1
    · subst a
      rw [Nat.sub_self,read_zero _ hl]
    rw [show i+1-a=i-a+1 by omega,read_next _ _ hl]
    exact hw a (by omega)
  have hn : ¬ Run.safe b s (Run.arc b s.last (f (i+1))) % (2^160-1) < d := by
    rw [safe_eq h hi hj]
    exact Nat.not_lt.mpr (room c u hd)
  simpa only [step,Run.choose,decide_eq_false hn,Bool.false_or] using hc

theorem reach (u : Stage e t f i (view s)) (hd : d+i = t) (hw : Written f i s.word)
    (hc : Run.search b done d s) :
    ∃ w, done w ∧ Written f t w := by
  induction d generalizing i s with
  | zero =>
    have he : i = t := by omega
    subst i
    exact ⟨s.word,hc,hw⟩
  | succ d ih =>
    rw [Run.search] at hc
    have ht := scan_true hc (u.live (i+1) (by omega) (by omega))
    obtain ⟨h₁,h₂,h₃⟩ := proceed c hf h u hd hw ht
    exact ih h₁ (by omega) h₂ h₃

omit hf in
theorem follows (hd : d+1 = t) (hm : ∀ i ≤ t, f 0 ≤ f i ∧ f i < v)
    (hb : FirstStep b v d done) :
    ∃ w, done w ∧ Written f t w := by
  have hlt (i : ℕ) (hi : i ≤ t) := (hm i hi).2
  obtain ⟨hi,hu⟩ := starts c hm
  let z := Run.start v (f 0)
  have h₀ : Stage e t f 0 (view z) := hu
  have hw : Written f 0 z.word := by
    intro a ha
    have : a = 0 := by omega
    subst a
    simpa only [Run.read,z,Run.start,Nat.sub_self,mul_zero,Nat.shiftRight_zero]
      using Nat.mod_eq_of_lt (c.low 0 (Nat.zero_le _))
  rw [← hd] at hi
  have ht := hb _ hi _ (c.low 1 (by omega)) (hu.live 1 (by omega) (by omega))
  obtain ⟨h₁,h₂,h₃⟩ := proceed c hlt h h₀ (by omega : d+1+0 = t) hw ht
  exact reach c hlt h h₁ (by omega) h₂ h₃

end Path

variable {n m d q : ℕ} [NeZero n] {z : Roster} {b : Run.Board} {done : ℕ → Bool}

theorem terminal (hn : d+1 < n) (hv : validSmall m z q)
    (he : Path.agrees b (tape z q) z.size) (hc : Path.FirstStep b z.size d done)
    (ho : Occurs n m z) :
    ∃ (f : Fin n → Face m) (w : ℕ), Pattern z f ∧ done w ∧
      Path.Written (position z f) (d+1) w := by
  obtain ⟨f,hf,hmin⟩ := ho (locate z)
  have hm (i : ℕ) (hi : i ≤ d+1) : position z f 0 ≤ position z f i ∧
      position z f i < z.size := by
    have hi' := hi.trans_lt hn
    refine ⟨?_,(hf.selected hi').1⟩
    rw [position,position,dite_eq_left hi',dite_eq_left (by omega : 0 < n)]
    exact hmin ⟨i,hi'⟩
  obtain ⟨w,hw,h'⟩ := Path.follows (hf.route hv hn) he rfl hm hc
  exact ⟨f,w,hf,hw,h'⟩

theorem blocked (hn : d+1 < n) (hv : validSmall m z q)
    (he : Path.agrees b (tape z q) z.size)
    (hc : Run.roots b z.size (d+1) (fun _ => false)) : ¬ Occurs n m z := by
  intro ho
  obtain ⟨_,_,_,hw,_⟩ := terminal hn hv he (Path.firstStep hc) ho
  exact Bool.false_ne_true hw

end RankCompetition.NR01.Gale.Small
