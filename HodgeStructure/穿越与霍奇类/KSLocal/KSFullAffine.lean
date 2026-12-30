import KSFullRepeated

namespace KSKoszul
variable {U : Type*} {C : Chart}

def varied (C : Chart) (a : C.M) (r : U → Fin 4 → C.M) : (reps U C).Row 0 :=
  (reps U C).initial (fun i => a +
    (C.f.1 • r (i 0) 0 + C.f.2 • r (i 0) 1 + C.g.1 • r (i 0) 2 + C.g.2 • r (i 0) 3))

theorem variedZero (C : Chart) (a : C.M) (r : U → Fin 4 → C.M) (i : Fin 1 → U) :
    combined C.f C.g (@Sub.sub C.M _ (varied C a r i 3 3) a) := by
  refine ⟨r (i 0) 0,r (i 0) 1,r (i 0) 2,r (i 0) 3,?_⟩
  exact add_sub_cancel_left a _

theorem variedDifference (C : Chart) (a : C.M) (r s : U → Fin 4 → C.M) (i j : Fin 1 → U) :
    combined C.f C.g (@Sub.sub C.M _ (varied C a r i 3 3) (varied C a s j 3 3)) := by
  have h := combinedSub (variedZero C a r i) (variedZero C a s j)
  let x : C.M := varied C a r i 3 3
  let y : C.M := varied C a s j 3 3
  change combined C.f C.g (x-a-(y-a)) at h
  change combined C.f C.g (x-y)
  rwa [sub_sub_sub_cancel_right] at h

def realizes (U : Type*) (C : Chart) (a b : C.M) :=
   ∀ r s : U → Fin 4 → C.M, ∃ x y,
     (repetition U C).cech.Cycle x ∧ (repetition U C).cech.Cycle y ∧
     x 0 = varied C a r ∧ y 0 = varied C b s ∧
     (repetition U C).cech.EqualNonzero x y

theorem repeatedPair (U : Type*) [Nonempty U] (C : Chart) (a b : C.M)
    (eq : a=b) (nz : ¬ combined C.f C.g a) : realizes U C a b := by
  subst b
  intro r s
  have pa : Atlas.single 4 (varied C a r) := fun _ => endSlot _
  have pb : Atlas.single 4 (varied C a s) := fun _ => endSlot _
  have e : (reps U C).same (varied C a r) (varied C a s) := fun i => variedDifference C a r s i i
  have z : (reps U C).live (varied C a r) := by
    obtain ⟨u⟩ := ‹Nonempty U›
    refine ⟨fun _ => u,?_⟩
    intro h
    apply nz
    let x : C.M := varied C a r (fun _ => u) 3 3
    have v : combined C.f C.g x := h
    have w : combined C.f C.g (x-a) := variedZero C a r (fun _ => u)
    simpa only [sub_sub_cancel] using combinedSub v w
  have hc := ((repetition U C).compatibility _ pa).mpr
    (repetitionTest (variedDifference C a r r))
  obtain ⟨x,y,hx,hy,ex,ey,ne,_⟩ := (repetition U C).cech.sameClassExists pa pb e z hc
  exact ⟨x,y,hx,hy,ex,ey,ne⟩

end KSKoszul
