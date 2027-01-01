import DegreeLiftWords

namespace DegreeLift

open Classical in
noncomputable def detector : Probe where
  atLevel d a := if Marked d a then 1 else 0
  scale d a k hk := by simp only [mark_scale hk]

theorem hit {d a} (h : Marked d a) : (letter d a).eval detector = 1 := by
  simp [letter, detector, h]

theorem miss {d a} (h : ¬Marked d a) : (letter d a).eval detector = 0 := by
  simp [letter, detector, h]

theorem same_mark {d a k b} (h : Marked d a ↔ Marked k b) :
    (letter d a).eval detector = (letter k b).eval detector := by
  by_cases v : Marked d a
  · rw [hit v,hit (h.mp v)]
  · rw [miss v,miss (mt h.mpr v)]

def Pass (x : Word) : Prop := x.eval detector % 2 = 0

theorem pass_add {x y : Word} (hx : Pass x) (hy : Pass y) : Pass (x+y) := by
  simp only [Pass, eval_add] at *
  omega

theorem pass_span {P : Word → Prop} (hP : ∀ x, P x → Pass x)
    {x : Word} (hx : Span P x) : Pass x := by
  induction hx with
  | gen h => exact hP _ h
  | zero => exact rfl
  | add _ _ hi hj => exact pass_add hi hj
  | neg _ hi =>
    simp only [Pass, eval_neg] at *
    omega

theorem pass_linear {x} (hx : Span LinearGen x) : Pass x := by
  refine pass_span ?_ hx
  intro y hy
  cases hy with
  | pair ha had =>
    rw [Pass,eval_add,same_mark (mark_neg (Nat.le_of_lt had))]
    omega
  | half hk => rw [Pass,miss (mark_half hk)]; decide

theorem tuple_append (d : Nat) (xs ys : List Nat) :
    tuple d (xs ++ ys) = tuple d xs + tuple d ys := by
  induction xs with
  | nil => exact eval_ext (by intro f; simp [tuple])
  | cons a xs ih =>
    apply eval_ext
    intro f
    simp only [List.cons_append, tuple, ih, eval_add]
    omega

theorem step_first (d k i t n : Nat) (f : Probe) :
    (firstLetters d k i t (n+1)).eval f = (firstLetters d k i t n).eval f +
       (letter d (t*(i+n*k)%d)).eval f := by
  simp [firstLetters,List.range_succ,List.map_append,tuple_append,tuple]

theorem count_none {d k i t : Nat} (ht : d.Coprime t) (n : Nat)
    (hh : ∀ j, j < n → ¬Marked d (i+j*k)) :
    (firstLetters d k i t n).eval detector = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [step_first,ih (fun j a => hh j (by omega)), miss]
    · rfl
    · rw [mark_mod,mark_unit _ ht]
      exact hh n (by omega)

theorem count_one {d k i t r : Nat} (ht : d.Coprime t) (n : Nat)
    (hr : r < n) (hh : ∀ j, j < n → (Marked d (i+j*k) ↔ j=r)) :
    (firstLetters d k i t n).eval detector = 1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [step_first]
    by_cases he : n=r
    · rw [count_none ht n,hit]
      · rfl
      · rw [mark_mod,mark_unit _ ht]
        exact (hh n (by omega)).mpr he
      · intro j hj
        rw [hh j (by omega)]
        omega

    · rw [ih (by omega) (fun j a => hh j (by omega)),miss]
      · rfl
      · rw [mark_mod,mark_unit _ ht,hh n (by omega)]
        exact he

theorem count_all {d k i t : Nat} (ht : d.Coprime t) (n : Nat)
    (hh : ∀ j, Marked d (i+j*k)) :
    (firstLetters d k i t n).eval detector = (n : Int) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [step_first,ih,hit]
    · omega
    · rw [mark_mod,mark_unit _ ht]
      exact hh n

theorem pass_standard_word {p k i t : Nat} (hp : Prime p)
    (hk : 0 < k) (ht : (p*k).Coprime t) :
    Pass (standardWord p k i t) := by
  have hp' : 0 < p := Nat.lt_of_lt_of_le (by decide : 0 < 2) hp.1
  have hd : 0 < p*k := Nat.mul_pos hp' hk
  have hs : (letter (p*k) (t*(p*k - (p*i) % (p*k)) % (p*k))).eval detector =
      (letter k i).eval detector := by
    apply same_mark
    rw [mark_mod,mark_unit _ ht,mark_neg (Nat.le_of_lt (Nat.mod_lt _ hd)),
        mark_mod,mark_scale hp']
  have hh : (if p = 2 then letter (p*k) (t*k % (p*k)) else 0).eval detector = 0 := by
    split
    · subst p
      apply miss
      rw [mark_mod,mark_unit _ ht]
      exact mark_half hk
    · rfl
  rw [Pass,standardWord,eval_add,eval_add,hs,hh]
  by_cases hi : Marked k i
  · rw [hit hi]
    by_cases he : p = 3
    · subst p
      rw [count_all ht 3 (marked_triple hk hi)]
      decide

    · obtain ⟨r,hr,h⟩ := marked_unique hk hi hp he
      rw [count_one ht p hr h]
      decide
  · rw [miss hi,count_none ht p]
    · decide
    · intro _ _ h
      exact hi (mark_origin h)

theorem pass_standard_gen {d : Nat} {x : Word} (hx : StandardGen d x) :
    Pass x := by
  obtain ⟨p,k,i,t,rfl,hp,hk,_,_,_,ht,rfl⟩ := hx
  exact pass_standard_word hp (by omega) ht

theorem pass_usual_at {d : Nat} {x : Word} (hx : UsualAt d x) : Pass x := by
  obtain ⟨a,b,ha,hb,rfl⟩ := hx
  exact pass_add (pass_linear ha.2) (pass_span (fun _ h => pass_standard_gen h) hb)

theorem pass_usual_any {x : Word} (hx : UsualAny x) : Pass x := by
  obtain ⟨a,b,ha,hb,rfl⟩ := hx
  refine pass_add (pass_linear ha) (pass_span ?_ hb)
  intro _ h
  obtain ⟨_,h'⟩ := h
  exact pass_standard_gen h'

end DegreeLift
