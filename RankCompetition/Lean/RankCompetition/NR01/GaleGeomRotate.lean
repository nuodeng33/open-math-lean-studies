module

public import RankCompetition.NR01.GaleGeomCuts

/-!
# Rotation of the polygon and the first twenty-five positions
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Gale

open RankCompetition.NR01.Odd Odd.Gon Transfer

variable {n : ℕ} [NeZero n] {p : Pair n 9}


open Real

theorem rotate_wave {f : Fin n → ℝ} (h : AffineWave f) (u : Fin n) :
    AffineWave (fun i => f (u+i)) := by
  obtain ⟨a,b,c,hf⟩ := h
  refine ⟨a,b*(root u).re+c*(root u).im,c*(root u).re-b*(root u).im,?_⟩
  intro i
  change f (u+i) = _
  rw [hf,← root_re,← root_im,Odd.Cubic.add_root,Complex.mul_re,Complex.mul_im,
    root_re i,root_im i]
  ring

def tick (hn : 25 ≤ n) (i : Fin 25) : Fin n := Fin.castLE hn i

omit [NeZero n] in
theorem tick_strict (hn : 25 ≤ n) : StrictMono (tick hn) :=
  fun _ _ h => Fin.lt_def.mpr (Fin.lt_def.mp h)

theorem tick_step (hn : 25 ≤ n) (i : Fin 24) :
    tick hn i.succ = tick hn i.castSucc + 1 := by
  apply Fin.ext
  rw [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (show 1 < n by omega)]
  change i.val+1 = (i.val+1) % n
  exact (Nat.mod_eq_of_lt (by omega)).symm

theorem later (hn : 25 ≤ n) {i : Fin 24} {k : Fin 25} (hi : i.succ < k) :
    tick hn i.succ ≠ tick hn k+1 := by
  intro he
  have hh := congrArg Fin.val he
  rw [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (show 1 < n by omega)] at hh
  change i.val + 1 = (k.val + 1) % n at hh
  have ht : i.val + 1 < k.val := Fin.lt_def.mp hi
  rcases (show k.val+1 ≤ n by omega).eq_or_lt with h|h
  · rw [h,Nat.mod_self] at hh
    omega
  rw [Nat.mod_eq_of_lt h] at hh
  omega

def initial (hn : 25 ≤ n) (D : Fin n → Face) (u : Fin n) (i : Fin 25) :=
  D (u + tick hn i)

namespace Chart

variable (C : Chart p) {D : Fin n → Face} {u : Fin n} {X Y : Face}

theorem change_held (hn : 25 ≤ n) (h : ∀ i, C.Carries (D i) i) (i : Fin 24) :
    C.Held (change (initial hn D u) i) (u + tick hn i.succ) := by
  apply Held.union
  · rw [tick_step,← add_assoc]
    exact (h _).2.2
  exact (h _).2.1

theorem avoids (hn : 25 ≤ n) (h : ∀ i, C.Carries (D i) i) (hs : C.Separates X Y) :
    Avoids (initial hn D u) X Y := by
  obtain ⟨f,hf,hne,hx,hy⟩ := hs
  intro i j k l hij hjk hkl hi hj hk hl
  have hmono : StrictMono (fun i : Fin 24 => tick hn i.succ) :=
    fun _ _ hh => tick_strict hn (Fin.succ_lt_succ_iff.mpr hh)
  have hz := (rotate_wave hf u).no_alternate (by omega)
    (hmono hij) (hmono hjk) (hmono hkl)
    (hx _ ((C.change_held hn h (u := u) i).below hi))
    (hy _ ((C.change_held hn h (u := u) j).below hj))
    (hx _ ((C.change_held hn h (u := u) k).below hk))
    (hy _ ((C.change_held hn h (u := u) l).below hl))
  apply hne
  funext x
  simpa using hz (x-u)

end Chart


end RankCompetition.NR01.Gale
