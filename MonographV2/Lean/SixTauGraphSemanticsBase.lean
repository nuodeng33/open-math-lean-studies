import SixTauGraphData
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

deriving instance DecidableEq for GraphOp

/-- Literal DAG semantics, separate from its numerical interval interpretation. -/
def graphOpReal (x v : ℕ → ℝ) : GraphOp → ℝ
  | .input i => x i
  | .const a b => (a : ℝ) / (b : ℝ)
  | .add i j => v i + v j
  | .sub i j => v i - v j
  | .mul i j => v i * v j

def GraphRealizes (g : Array GraphOp) (x v : ℕ → ℝ) : Prop :=
  ∀ i op, g[i]? = some op → v i = graphOpReal x v op

def findOp (g : Array GraphOp) (op : GraphOp) : Option ℕ :=
  g.findIdx? (fun a => decide (a = op))

theorem findOp_spec {g : Array GraphOp} {op : GraphOp} {i : ℕ}
    (h : findOp g op = some i) : g[i]? = some op := by
  have hh := Array.findIdx?_eq_some_iff_getElem.mp h
  obtain ⟨hi,he,_⟩ := hh
  rw [Array.getElem?_eq_getElem hi,of_decide_eq_true he]

inductive RawSymbol where
  | scalar (q : ℚ)
  | node (i : ℕ)
deriving DecidableEq

def RawSymbol.eval (v : ℕ→ℝ) : RawSymbol → ℝ
  | .scalar q => (q:ℝ)
  | .node i => v i

def RawSymbol.asNode (g : Array GraphOp) : RawSymbol → Option ℕ
  | .node i => some i
  | .scalar q => findOp g (.const q.num (q.den:ℤ))

theorem asNode_sound {g : Array GraphOp} {x v : ℕ→ℝ} (hg : GraphRealizes g x v)
    (a : RawSymbol) {i : ℕ} (h : a.asNode g = some i) : v i = a.eval v := by
  cases a with
  | node j => simpa [RawSymbol.asNode,RawSymbol.eval] using congrArg (fun p : Option ℕ => p.map v) h.symm
  | scalar q =>
    have hi := hg i (.const q.num (q.den:ℤ)) (findOp_spec h)
    simpa [graphOpReal,RawSymbol.eval,Rat.cast_def] using hi

def rawBin (g : Array GraphOp) (op : ℕ → ℕ → GraphOp) (a b : RawSymbol) : Option RawSymbol := do
  let i ← a.asNode g
  let j ← b.asNode g
  let k ← findOp g (op i j)
  pure (.node k)

theorem rawBin_sound {g : Array GraphOp} {x v : ℕ→ℝ} (hg : GraphRealizes g x v)
    (op : ℕ→ℕ→GraphOp) (f : ℝ→ℝ→ℝ)
    (hs : ∀ i j, graphOpReal x v (op i j) = f (v i) (v j))
    (a b c : RawSymbol) (h : rawBin g op a b = some c) :
    c.eval v = f (a.eval v) (b.eval v) := by
  cases ha : a.asNode g with
  | none => simp [rawBin,ha] at h
  | some i =>
    cases hb : b.asNode g with
    | none => simp [rawBin,ha,hb] at h
    | some j =>
      cases hc : findOp g (op i j) with
      | none => simp [rawBin,ha,hb,hc] at h
      | some k =>
        simp [rawBin,ha,hb,hc] at h
        subst c
        change v k = _
        rw [hg k (op i j) (findOp_spec hc),hs,asNode_sound hg a ha,asNode_sound hg b hb]

/-- Python Node.make canonicalizes commutative operand IDs by min/max. -/
def addOp (i j : ℕ) : GraphOp := .add (min i j) (max i j)
def mulOp (i j : ℕ) : GraphOp := .mul (min i j) (max i j)

theorem addOp_real (x v : ℕ→ℝ) (i j : ℕ) :
    graphOpReal x v (addOp i j) = v i + v j := by
  rcases le_total i j with h|h
  · simp [addOp,graphOpReal,min_eq_left h,max_eq_right h]
  · simp [addOp,graphOpReal,min_eq_right h,max_eq_left h,add_comm]

theorem mulOp_real (x v : ℕ→ℝ) (i j : ℕ) :
    graphOpReal x v (mulOp i j) = v i * v j := by
  rcases le_total i j with h|h
  · simp [mulOp,graphOpReal,min_eq_left h,max_eq_right h]
  · simp [mulOp,graphOpReal,min_eq_right h,max_eq_left h,mul_comm]

/-- Actual simplifications in original Node: scalar arithmetic, add/sub 0,
multiply 0 and 1, otherwise a checked DAG lookup. -/
def rawAdd (g : Array GraphOp) (a b : RawSymbol) : Option RawSymbol :=
  match a,b with
  | .scalar q,.scalar r => some (.scalar (q+r))
  | .node i,.scalar r => if r=0 then some (.node i) else rawBin g addOp a b
  | .scalar q,.node j => if q=0 then some (.node j) else rawBin g addOp a b
  | .node _,.node _ => rawBin g addOp a b

def rawSub (g : Array GraphOp) (a b : RawSymbol) : Option RawSymbol :=
  match a,b with
  | .scalar q,.scalar r => some (.scalar (q-r))
  | .node i,.scalar r => if r=0 then some (.node i) else rawBin g GraphOp.sub a b
  | _,_ => rawBin g GraphOp.sub a b

def rawMul (g : Array GraphOp) (a b : RawSymbol) : Option RawSymbol :=
  match a,b with
  | .scalar q,.scalar r => some (.scalar (q*r))
  | .node i,.scalar r => if r=0 then some (.scalar 0) else if r=1 then some (.node i) else rawBin g mulOp a b
  | .scalar q,.node j => if q=0 then some (.scalar 0) else if q=1 then some (.node j) else rawBin g mulOp a b
  | .node _,.node _ => rawBin g mulOp a b

theorem rawAdd_sound {g : Array GraphOp} {x v : ℕ→ℝ} (hg : GraphRealizes g x v)
    (a b c : RawSymbol) (h : rawAdd g a b = some c) : c.eval v = a.eval v + b.eval v := by
  cases a with
  | scalar q =>
    cases b with
    | scalar r =>
      simp [rawAdd] at h; subst c; simp [RawSymbol.eval]
    | node j =>
      by_cases hz:q=0
      · simp [rawAdd,hz] at h; subst c; simp [RawSymbol.eval,hz]
      · exact rawBin_sound hg addOp (·+·) (addOp_real x v) _ _ _ (by simpa [rawAdd,hz] using h)
  | node i =>
    cases b with
    | scalar r =>
      by_cases hz:r=0
      · simp [rawAdd,hz] at h; subst c; simp [RawSymbol.eval,hz]
      · exact rawBin_sound hg addOp (·+·) (addOp_real x v) _ _ _ (by simpa [rawAdd,hz] using h)
    | node j =>
      exact rawBin_sound hg addOp (·+·) (addOp_real x v) _ _ _ h

theorem rawSub_sound {g : Array GraphOp} {x v : ℕ→ℝ} (hg : GraphRealizes g x v)
    (a b c : RawSymbol) (h : rawSub g a b = some c) : c.eval v = a.eval v - b.eval v := by
  cases a with
  | scalar q =>
    cases b with
    | scalar r =>
      simp [rawSub] at h; subst c; simp [RawSymbol.eval]
    | node j =>
      exact rawBin_sound hg GraphOp.sub (·-·) (fun _ _=>rfl) _ _ _ h
  | node i =>
    cases b with
    | scalar r =>
      by_cases hz:r=0
      · simp [rawSub,hz] at h; subst c; simp [RawSymbol.eval,hz]
      · exact rawBin_sound hg GraphOp.sub (·-·) (fun _ _=>rfl) _ _ _ (by simpa [rawSub,hz] using h)
    | node j =>
      exact rawBin_sound hg GraphOp.sub (·-·) (fun _ _=>rfl) _ _ _ h

theorem rawMul_sound {g : Array GraphOp} {x v : ℕ→ℝ} (hg : GraphRealizes g x v)
    (a b c : RawSymbol) (h : rawMul g a b = some c) : c.eval v = a.eval v * b.eval v := by
  cases a with
  | scalar q =>
    cases b with
    | scalar r =>
      simp [rawMul] at h; subst c; simp [RawSymbol.eval]
    | node j =>
      by_cases hz:q=0
      · simp [rawMul,hz] at h; subst c; simp [RawSymbol.eval,hz]
      · by_cases ho:q=1
        · simp [rawMul,ho] at h; subst c; simp [RawSymbol.eval,ho]
        · exact rawBin_sound hg mulOp (·*·) (mulOp_real x v) _ _ _ (by simpa [rawMul,hz,ho] using h)
  | node i =>
    cases b with
    | scalar r =>
      by_cases hz:r=0
      · simp [rawMul,hz] at h; subst c; simp [RawSymbol.eval,hz]
      · by_cases ho:r=1
        · simp [rawMul,ho] at h; subst c; simp [RawSymbol.eval,ho]
        · exact rawBin_sound hg mulOp (·*·) (mulOp_real x v) _ _ _ (by simpa [rawMul,hz,ho] using h)
    | node j =>
      exact rawBin_sound hg mulOp (·*·) (mulOp_real x v) _ _ _ h

/-- Its meaning is independently built by real arithmetic on the original
input variables; raw computation only locates the corresponding DAG node.
Failure of a lookup never becomes a correctness assumption. -/
structure Matched (g : Array GraphOp) where
  raw : Option RawSymbol
  meaning : (ℕ→ℝ) → ℝ
  cert : ∀ x v, GraphRealizes g x v → ∀ a, raw = some a → a.eval v = meaning x

def Matched.rat {g : Array GraphOp} (q : ℚ) : Matched g :=
  ⟨some (.scalar q),fun _ => (q:ℝ),by intros; rename_i _ _ _ _ h; cases h; rfl⟩

def Matched.input (g : Array GraphOp) (i : ℕ) : Matched g :=
  ⟨(findOp g (.input i)).map RawSymbol.node,fun x=>x i,by
    intro x v hg a ha
    cases h : findOp g (.input i) with
    | none => simp [h] at ha
    | some j =>
      simp [h] at ha; subst a
      exact hg j (.input i) (findOp_spec h)⟩

def Matched.bin {g : Array GraphOp}
    (o : Array GraphOp→RawSymbol→RawSymbol→Option RawSymbol) (f : ℝ→ℝ→ℝ)
    (hs : ∀ x v, GraphRealizes g x v → ∀ a b c, o g a b = some c → c.eval v=f (a.eval v) (b.eval v))
    (a b : Matched g) : Matched g :=
  ⟨do let x←a.raw; let y←b.raw; o g x y,
    fun x=>f (a.meaning x) (b.meaning x),by
      intro x v hg c hc
      cases ha:a.raw with
      | none => simp [ha] at hc
      | some u =>
        cases hb:b.raw with
        | none => simp [ha,hb] at hc
        | some t =>
          simp [ha,hb] at hc
          rw [hs x v hg u t c hc,a.cert x v hg u ha,b.cert x v hg t hb]⟩

instance {g : Array GraphOp} (n : ℕ) : OfNat (Matched g) n := ⟨Matched.rat (n:ℚ)⟩
instance {g : Array GraphOp} : Inhabited (Matched g) := ⟨0⟩
instance {g : Array GraphOp} : Add (Matched g) := ⟨Matched.bin rawAdd (·+·) (fun _ _ hg=>rawAdd_sound hg)⟩
instance {g : Array GraphOp} : Sub (Matched g) := ⟨Matched.bin rawSub (·-·) (fun _ _ hg=>rawSub_sound hg)⟩
instance {g : Array GraphOp} : Mul (Matched g) := ⟨Matched.bin rawMul (·*·) (fun _ _ hg=>rawMul_sound hg)⟩

/-- Literal Python A[::2] and A[1::2] with original list order. -/
def evenParts {g : Array GraphOp} (A : Array (Matched g)) : Array (Matched g) :=
  ((List.range ((A.size+1)/2)).map (fun i=>A[2*i]!)).toArray
def oddParts {g : Array GraphOp} (A : Array (Matched g)) : Array (Matched g) :=
  ((List.range (A.size/2)).map (fun i=>A[2*i+1]!)).toArray

/-- Exact original cv sum, including negative Python index parameter
(the valid subrange excludes negative indices). -/
def cv6 {g : Array GraphOp} (A B : Array (Matched g)) (i : ℤ) : Matched g :=
  (List.range A.size).foldl (fun (s : Matched g) (r : ℕ) =>
    let j:=i-(r:ℤ)
    if 0≤j ∧ j<(B.size:ℤ) then s+A[r]!*B[j.toNat]! else s) 0

def product6 {g : Array GraphOp} (tau kap : Matched g) (A B : Array (Matched g)) (n : ℕ) : Matched g :=
  let p:ℤ := (n/2:ℕ)
  let a:=evenParts A; let b:=oddParts A; let c:=evenParts B; let d:=oddParts B
  if n%2=1 then cv6 a d p+cv6 b c p
  else cv6 a c p+tau*cv6 b d (p-1)+kap*cv6 b d p

def addScaled6 {g : Array GraphOp} (A B : Array (Matched g)) (t : Matched g) : Array (Matched g) :=
  (List.range B.size).foldl (fun a i=>a.set! i (a[i]!+B[i]!*t)) A

/-- Actual original b_three_check.equations in tau mode (swap=True),
with exactly its original array slots and sequence of pivot corrections. -/
def sixTauMatched : Array (Matched sixTauOps) :=
  let x:=fun i=>Matched.input sixTauOps i
  let y:=fun i=>Matched.input sixTauOps (12+i)
  let g:=x 0; let r6:=x 1; let n4:=x 2; let n2:=x 3; let n0:=x 4
  let lam:=x 5; let s:=x 6; let q:=x 7; let v:=x 8; let r5:=x 9; let n1:=x 10
  let tau:=x 11; let xi:=y 0; let kap:=y 25
  let half:=Matched.rat (g:=sixTauOps) (1/2)
  let third:=Matched.rat (g:=sixTauOps) (1/3)
  let prod:=product6 tau kap
  let Y:Array (Matched sixTauOps):=((Array.replicate 33 0).set! 32 1).set! 29 1
  let Y:=Y.set! 27 xi
  let slots:Array ℕ:=#[28,26,25,24,23,22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,3]
  let Y:=(List.range 24).foldl (fun Y i=>Y.set! slots[i]! (y (i+1))) Y
  let d:=Matched.rat (g:=sixTauOps) (-3)*half
  let e:=(1-3*v)*half
  let z:=v+xi*third-e
  let h:=z-e-v*d+2*d*e
  let H:Array (Matched sixTauOps):=#[0,0,0,z,0,v,1,0,1]
  let L:Array (Matched sixTauOps):=#[0,e,d,0,1]
  let T:=Array.ofFn (fun i:Fin 13=>prod H L i.val)
  let gh:=g-T[8]!
  let A:=r6-T[6]!-gh
  let B:=r5-T[5]!-v*gh
  let T:=addScaled6 T (#[0,0]++L) A
  let T:=addScaled6 T (Array.ofFn fun i:Fin 6=>prod L #[0,1] i.val) B
  let T:=T.set! 3 (T[3]!-lam*h)
  let G:=addScaled6 T H gh
  let G:=(((G.set! 0 n0).set! 1 n1).set! 2 n2).set! 4 n4
  let F:Array (Matched sixTauOps):=(List.range 20).foldl (fun F k=>
    let i:=32-k
    F.set! (i-12) (Y[i]!-prod F G i)) (Array.replicate 21 0)
  let W:=Array.ofFn (fun i:Fin 13=>Y[i.val]!-prod F G i.val)
  let a:=W[12]!; let c:=W[8]!-a*T[8]!
  let out:=#[11,10,9,7,6,5,3].map (fun i:ℕ=>W[i]!-a*T[i]!-(if i≤8 then c*H[i]! else 0))
  let J:=addScaled6 T L q
  let D:=addScaled6 H L s
  let resid:=fun J D w wh (i:ℕ)=>((F[i]!-prod J D i)-(if i≤12 then w*T[i]! else 0))-(if i≤8 then wh*H[i]! else 0)
  /- Python residual only subtracts these terms when the condition holds.
     Subtracting scalar 0 is the same original Node simplification. -/
  let J:=addScaled6 J H (resid J D 0 0 16)
  let D:=D.set! 2 (D[2]!+resid J D 0 0 14)
  let D:=D.set! 1 (D[1]!+resid J D 0 0 13)
  let w:=resid J D 0 0 12
  let J:=J.set! 2 (J[2]!+resid J D w 0 10)
  let J:=J.set! 1 (J[1]!+resid J D w 0 9)
  let wh:=resid J D w 0 8
  out++#[11,7,6,5,3].map (resid J D w wh)

def sixTauActualResidual (x : ℕ→ℝ) (i:Fin 12) : ℝ :=
  (sixTauMatched[i.val]!).meaning x


#print axioms findOp_spec
#print axioms rawBin_sound
end
end ChapterSixVolume
