module

public import Histories.Prefix
import all MatrixCertificates.MultiplicationHighStrip

/-! The degree-23 through degree-32 strip, with the other 23 coefficients free. -/

@[expose] public section

namespace MultiplicationBudget.Histories
open Polynomial MultiplicationBudget.Normal Symbolic Classify32 HighStrip
noncomputable section


def Strip (p : Poly) : Prop := ∃ c u v w, p ∈ quartic (G c) (H c u v w)

/-- Nine parameters for the high part and one parameter per lower row. -/
theorem strip_cover : Covered 32 Strip := by
  let A := Fin 9 ⊕ Fin 23
  let F : Polynomial (Coeff A) := score (fun i => MvPolynomial.X (Sum.inl i))
  let rows (i : Fin 33) : Coeff A :=
    if hi : i.val < 23 then MvPolynomial.X (Sum.inr ⟨i.val,hi⟩) else F.coeff i
  refine Covered.of_chart rows (by simp [A]) ?_
  rintro p ⟨c,u,v,w,hp⟩
  obtain ⟨z,hz⟩ := reproduce c u v w hp
  let y : A → ℝ := Sum.elim z (fun i => p.coeff i)
  have map : F.map (MvPolynomial.eval y) = score z := by
    unfold F
    rw [score_map]
    congr 1
    funext i
    simp [y]
  refine ⟨y,fun i => ?_⟩
  unfold rows vector
  split
  · rw [MvPolynomial.eval_X]; rfl
  · let j : Fin 10 := ⟨i.val-23,by omega⟩
    have e : i.val=23+j.val := by simp only [j]; omega
    rw [e,hz j,←map,Polynomial.coeff_map]

def depth : Degrees → List ℕ → History → ℕ
  | _, lev, [] => maxOrd lev
  | ds, lev, (a,b)::h =>
      depth (extendDegrees ds a b)
        ((accessible lev (ds.idxOf a) + accessible lev (ds.idxOf b))::lev) h

variable {g f p : Poly} {V W : State} {ds : Degrees} {lev : List ℕ} {h : History}

/-- Propagate the ordinary word degree for exactly the labels in the
remaining suffix. An alternative legal choice at a gate is irrelevant. -/
theorem depth_walk (run : Walk V h W) (s : Strict ds h)
    {bs : List Poly} (c : Compatible bs ds) (ord : Ordinary g f bs lev)
    (inc : V ≤ spanList bs) : W ≤ WS g f (depth ds lev h) := by
  induction h generalizing V bs ds lev with
  | nil =>
    obtain rfl := walk_nil_iff.mp run
    exact inc.trans (ord_span ord)
  | cons t h ih =>
    rcases t with ⟨a,b⟩
    rw [Strict] at s
    obtain ⟨xs,ys,_,_,U,sub,tail⟩ := normalized_step run c inc s.1.1
    rw [depth]
    exact ih tail s.2 (compatible_product c s.1 xs ys)
      (.cons (wmul (ordinary_factor ord _ _) (ordinary_factor ord _ _)) ord) sub

def octDegrees : Degrees := [0,1,2,4,8]
def octLevels := [1,1,1,1]

theorem strip_suffix (s : Strict octDegrees h) (small : depth octDegrees octLevels h ≤ 4)
    (pr : Reaches (inputs ℝ) (doubles 1 3 ++ h) p) : Strip p := by
  obtain ⟨W,run,hp⟩ := pr
  obtain ⟨V,left,right⟩ := walk_append_iff.mp run
  obtain ⟨θ,c,inc⟩ := octic_prefix left
  obtain ⟨a,u,v,w,ord⟩ := octic_depth θ
  exact ⟨a,u,v,w,wmono small (depth_walk right s c ord inc hp)⟩

end
end MultiplicationBudget.Histories
