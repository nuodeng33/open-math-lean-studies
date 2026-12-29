import OddDescent

noncomputable section
namespace OddCube
variable {V W : Type}

def SymmetricCo (f : Co V) := ∀ l r, List.Perm l r → f l = f r
def Reduced (f : Co V) := ∀ l, ¬ l.Nodup → f l = false
def Degree (n : ℕ) (f : Co V) := ∀ l, l.length < n → f l = false

theorem symFront {f : Co V} (hs : SymmetricCo f) (a : V) : SymmetricCo (front a f) :=
  fun _ _ h => hs _ _ (h.cons a)

theorem symDelta {f : Co V} (hs : SymmetricCo f) : SymmetricCo (delta f) := by
  intro l r h
  induction h generalizing f with
  | nil => rfl
  | cons a h ih =>
    rw [delta,delta,hs _ _ h,ih (symFront hs a)]
  | swap a b l =>
    have e : front a (front b f) = front b (front a f) := by
      funext s
      exact hs _ _ (.swap a b s)
    simp only [delta,e]
    exact Bool.xor_left_comm _ _ _
  | trans _ _ h1 h2 => exact (h1 hs).trans (h2 hs)

theorem delta_zero {f : Co V} (h : ∀ s, f s = false) (l) : delta f l = false := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih =>
    rw [delta,h,ih (f:=front a f) (fun s => h (a::s))]
    rfl

theorem redFront {f : Co V} (hr : Reduced f) (a : V) : Reduced (front a f) :=
  fun _ hl => hr _ (fun h => hl (List.nodup_cons.mp h).2)

theorem redDelta {f : Co V} (hs : SymmetricCo f) (hr : Reduced f) :
    Reduced (delta f) := by
  classical
  intro l hn
  induction l generalizing f with
  | nil => rfl
  | cons a l ih =>
    by_cases h : a ∈ l
    · have e := List.perm_cons_erase h
      rw [symDelta hs _ _ (e.cons a),delta,delta]
      have z : ∀ s, front a (front a f) s = false :=
        fun s => hr (a::a::s) (by simp)
      rw [delta_zero z,Bool.xor_false]
      exact Bool.xor_self _
    · have t := fun n => hn (List.nodup_cons.mpr ⟨h,n⟩)
      rw [delta,hr l t,ih (symFront hs a) (redFront hr a) t]
      rfl

theorem degreeNext {f : Co V} {n : ℕ} (hd : Degree n f) : Degree (n+1) (delta f) := by
  intro l h
  induction l generalizing f n with
  | nil => rfl
  | cons a l ih =>
    have hn : l.length < n := by simpa using h
    cases n with
    | zero => omega
    | succ n =>
      have t : Degree n (front a f) := by
        intro s hst
        exact hd _ (by simpa)
      rw [delta,hd _ hn,ih t hn]
      rfl

end OddCube
