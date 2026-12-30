import KSFullTagExtra

namespace KSTag
open KSSeed KSOuter KSTorus
open scoped Matrix Manifold ContDiff
noncomputable section

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]

def first : Bool → Bool → (Four → G) → G
  | false,false,x => x 2 + x 3
  | false,true,x  => x 0 - x 1
  | true,false,x  => x 0 + x 3
  | true,true,x   => -(x 1) - x 2

def second : Bool → Bool → (Four → G) → G
  | false,false,x => x 0 + x 1
  | false,true,x  => -(x 2) + x 3
  | true,false,x  => x 0 - x 3
  | true,true,x   => x 1 - x 2

def pivot : Bool → Bool → (Four → G) → G
  | false,c,x => second false c x
  | true,false,x => x 0
  | true,true,x => -(x 2)

theorem recovery (k : Bool) (x : Four → G) :
    pivot true k x + pivot true k x - first true k x = second true k x := by
  cases k <;> simp only [pivot,first,second] <;> abel

def observe (b k : Bool) : KSGrid.Shape → (Four → G) → G × G
  | .base,_ => (0,0)
  | .fst,x => (first b k x,0)
  | .snd,x => (0,second b k x)
  | .both,x => (first b k x,pivot b k x)

def sift : KSGrid.Shape → G × G → G × G
  | .base,_ => (0,0)
  | .fst,p => (p.1,0)
  | .snd,p => (0,p.2)
  | .both,p => p

def fill (b : Bool) : KSGrid.Shape → G × G → G × G
  | .snd,p => if b then (p.2,p.2) else (0,p.2)
  | _,p => p

def includeBoth : Bool → Bool → G × G → (Four → G)
  | false,false,(u,v) => ![v,0,u,0]
  | false,true,(u,v)  => ![u,0,0,v]
  | true,false,(u,v)  => ![v,0,0,u-v]
  | true,true,(u,v)   => ![0,v-u,-v,0]

def sectionAt (b k : Bool) (s : KSGrid.Shape) (p : G × G) :=
  includeBoth b k (fill b s p)

theorem retract (b k : Bool) (s : KSGrid.Shape) (p : G × G) :
    observe b k s (sectionAt b k s p) = sift s p := by
  rcases p with ⟨u,v⟩
  cases b <;> cases k <;> cases s <;>
    simp [observe,sectionAt,fill,sift,includeBoth,first,second,pivot]

theorem normalized (b k : Bool) (s : KSGrid.Shape) (x : Four → G) :
    sift s (observe b k s x) = observe b k s x := by cases s <;> rfl

theorem subtract (b k : Bool) (s : KSGrid.Shape) (x y : Four → G) :
    observe b k s (x-y) = observe b k s x - observe b k s y := by
  cases s <;> cases b <;> cases k <;> apply Prod.ext <;>
    simp [observe,pivot,first,second] <;> abel

theorem mapped (f : G →+ H) (b k : Bool) (s : KSGrid.Shape) (x : Four → G) :
    observe b k s (f ∘ x) = Prod.map f f (observe b k s x) := by
  cases s <;> cases b <;> cases k <;> simp [observe,pivot,first,second]

theorem sectionMap (f : G →+ H) (b k : Bool) (s : KSGrid.Shape) (p : G × G) :
    f ∘ sectionAt b k s p = sectionAt b k s (Prod.map f f p) := by
  rcases p with ⟨u,v⟩
  have e (q : G × G) : f ∘ includeBoth b k q = includeBoth b k (Prod.map f f q) := by
    rcases q with ⟨r,t⟩
    funext i
    cases b <;> cases k <;> fin_cases i <;> simp [includeBoth]
  rw [sectionAt,e,sectionAt]
  cases b <;> cases s <;> simp [fill]

theorem sectionZero (b k : Bool) (s : KSGrid.Shape) :
    sectionAt b k s (0:G × G) = 0 := by
  have f : fill b s (0:G × G) = 0 := by cases b <;> cases s <;> rfl
  rw [sectionAt,f]
  funext i
  cases b <;> cases k <;> fin_cases i <;> simp [includeBoth]

end
end KSTag