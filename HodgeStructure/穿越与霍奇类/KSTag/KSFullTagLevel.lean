import KSFullTagShapes

namespace KSTag
open KSSeed KSOuter KSTorus
open scoped Matrix Manifold ContDiff
noncomputable section

abbrev Desc (b : Bool) (s : KSGrid.Shape) := KSGrid.part (extra b) s

def stamp (b : Bool) : (s : KSGrid.Shape) → Desc b s → Mark
  | .base,_ => (0,0)
  | .fst,r => (label r,0)
  | .snd,r => (0,label r)
  | .both,r => both b r

theorem stampInj (b : Bool) (s : KSGrid.Shape) : Function.Injective (stamp b s) := by
  cases s
  · exact fun _ _ _ => Subsingleton.elim (α:=Unit) _ _
  · exact fun _ _ h => labelInjective (congrArg Prod.fst h)
  · exact fun _ _ h => labelInjective (congrArg Prod.snd h)
  exact bothInjective _

theorem stampFixed (b : Bool) (s : KSGrid.Shape) (r : Desc b s) :
    sift s (stamp b s r) = stamp b s r := by cases s <;> rfl

theorem sifts (b k : Bool) (s : KSGrid.Shape) (x : Four → Surface) :
    test b k s (fun p => induce Z p = 0) x ↔
      ∃ r, observe b k s x = stamp b s r := by
  cases s
  · exact ⟨fun _ => ⟨(),rfl⟩,fun _ => ⟨by simp [selects],by simp [selects]⟩⟩
  · change _ ↔ ∃ r : Fin 32, (first b k x,(0:Surface)) = (label r,0)
    simp [test,selects,eq_comm]
    exact eq_comm.trans labelRange
  · change _ ↔ ∃ r : Fin 32, ((0:Surface),second b k x) = (0,label r)
    simp [test,selects,eq_comm]
    exact eq_comm.trans labelRange
  change _ ↔ ∃ r, (first b k x,pivot b k x) = both b r
  conv_rhs =>
    arg 1
    ext r
    rw [eq_comm]
  rw [←bothRange]
  have t : tail b (first b k x,pivot b k x) = second b k x := by
    cases b
    · rfl
    exact recovery k x
  rw [t]
  simp [test,selects]

theorem lowerTest (b k : Bool) (s : KSGrid.Shape) (x : Ambient Four) :
    test b k s (fun u => quotient (lambda u) = 0) x ↔
    test b k s (fun p => induce Z p = 0) (Atlas.project x) := by
  have a : first b k (Atlas.project x) = quotient (first b k x) := by
    cases b <;> cases k <;> simp [first,Atlas.project]
  have c : second b k (Atlas.project x) = quotient (second b k x) := by
    cases b <;> cases k <;> simp [second,Atlas.project]
  simp only [test,a,c,lambdaOnCover]

def view (b : Bool) (s : Vertex) (p : Atlas.Base Four) :=
  observe b (kind s) (KSGrid.shape s) p

theorem atLevel (b : Bool) (s : Vertex) (x : Ambient Four) :
    Atlas.levelAt (vertex b s) x ↔
      ∃ r, view b s (Atlas.project x) = stamp b (KSGrid.shape s) r :=
  (drawn b s (fun v => quotient (lambda v) = 0) x).trans
    ((lowerTest _ _ _ _).trans (sifts _ _ _ _))

end
end KSTag