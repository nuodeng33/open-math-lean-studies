import TurnsLabels

namespace GridTurns

variable {k : ℕ}


def toggle (u : Word k) (i : Fin k) : Word k :=
   fun j => if j = i then !(u j) else u j

theorem bool_access (P : Word k → Prop)
    (h : ∀ u i, P u → P (toggle u i)) {u : Word k} (hu : P u) (v : Word k) : P v := by
  have g (s : Finset (Fin k)) : P (fun j => if j ∈ s then v j else u j) := by
    induction s using Finset.induction_on with
    | empty => simpa using hu
    | @insert i s hi ih =>
      let f : Word k := fun j => if j ∈ s then v j else u j
      by_cases e : u i = v i
      · have he : (fun j => if j ∈ insert i s then v j else u j) = f := by
          funext j
          by_cases hji : j = i
          · subst j; simp [f,e]
          · simp [f,hji]
        rw [he]
        exact ih
      · have hh : ∀ x y : Bool, x ≠ y → y = (!x) := by decide
        have he : (fun j => if j ∈ insert i s then v j else u j) = toggle f i := by
          funext j
          by_cases hji : j = i
          · subst j; simp [toggle,f,hi,hh _ _ e]
          · simp [f,toggle,hji]
        rw [he]
        exact h f i ih
  simpa using g Finset.univ

def bounce (x : Vertex k) (a : Cut k) : Vertex k :=
    step (step x a false) a (!x.mark)

theorem bounce_eq (e r : Word k) (z : Bool) (a : Cut k) :
    bounce ⟨e,z,r⟩ a = ⟨e,!z,fun i => r i ^^ (e i ^^ bit a i)⟩ := by
  have hb : ∀ x b : Bool, (x ^^ b ^^ b) = x := by decide
  have h : ∀ x u t b : Bool,
      patch (x ^^ b) (patch x u t (x ^^ b) false) false (x ^^ b ^^ b) (!t)
        = (u ^^ (x ^^ b)) := by decide
  exact vertex_eq (funext (fun i => hb (e i) (bit a i))) rfl
    (funext (fun i => h (e i) (r i) z (bit a i)))

theorem flip_tilt (e r : Word k) (z : Bool) (i : Fin k) :
    bounce (bounce ⟨e,z,r⟩ i.castSucc) i.succ = ⟨e,z,toggle r i⟩ := by
  rw [bounce_eq,bounce_eq,Bool.not_not]
  refine vertex_eq rfl rfl ?_
  funext j
  change (r j ^^ (e j ^^ bit i.castSucc j) ^^ (e j ^^ bit i.succ j)) = toggle r i j
  by_cases he : j = i
  · subst j
    simp [bit,toggle]
  · have hb : bit i.castSucc j = bit i.succ j := by
      simp [bit]; omega
    rw [hb]
    have ht : ∀ x y : Bool, (x ^^ y ^^ y) = x := by decide
    simpa only [toggle,ite_eq_right he] using ht (r j) (e j ^^ bit i.succ j)

theorem flip_row (x : Vertex k) (i : Fin k) :
    (step (step x i.castSucc false) i.succ false).row = toggle x.row i := by
  funext j
  change (x.row j ^^ bit i.castSucc j ^^ bit i.succ j) = toggle x.row i j
  by_cases he : j = i
  · subst j; simp [toggle,bit]
  · have hb : bit i.castSucc j = bit i.succ j := by
      simp [bit]; omega
    rw [hb]
    have ht : ∀ x y : Bool, (x ^^ y ^^ y) = x := by decide
    simpa only [toggle,ite_eq_right he] using ht (x.row j) (bit i.succ j)

end GridTurns
