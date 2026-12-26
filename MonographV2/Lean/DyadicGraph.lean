import DyadicJetFreeze
namespace ChapterSixVolume
inductive FValue where
 | scalar (a:DyadicIvl)
 | jet (a:FrozenDyadicJet)

def FValue.toJet (x:FValue) (n K:ℕ):FrozenDyadicJet := match x with
 | .jet j=>j
 | .scalar c=>⟨c,Array.replicate n ⟨0,0⟩,Array.replicate n (Array.replicate n ⟨0,0⟩),Array.replicate K ⟨0,0⟩⟩
inductive GraphOp where
 | input (i:ℕ)
 | const (a b:ℤ)
 | add (i j:ℕ)
 | sub (i j:ℕ)
 | mul (i j:ℕ)

structure GraphState where
  val : Array (Option FValue)
  refs : Array ℕ
  fresh : ℕ

def GraphState.lookup (s:GraphState) (i:ℕ):Option FValue := (s.val[i]?).join

def GraphState.release (s:GraphState) (i:ℕ):Option GraphState := do
  let r←s.refs[i]?
  if r=0 then none else
    let r':=r-1
    pure {s with refs:=s.refs.set! i r',val:=if r'=0 then s.val.set! i none else s.val}

def GraphState.pushRelease (s:GraphState) (v:FValue) (i j:ℕ):Option GraphState := do
  let s:={s with val:=s.val.push (some v)}
  let s←s.release i
  s.release j

def graphStep (S:ℤ) (n K:ℕ) (inputs:Array FrozenDyadicJet) (s:GraphState) (op:GraphOp):Option GraphState := do
  let r←s.refs[s.val.size]?
  if r=0 then pure {s with val:=s.val.push none} else
  match op with
  | .input i => do let v←inputs[i]?; pure {s with val:=s.val.push (some (.jet v))}
  | .const a b => if 0<b then pure {s with val:=s.val.push (some (.scalar (DyadicIvl.ofFrac S a b)))} else none
  | .add i j => do let x←s.lookup i; let y←s.lookup j; s.pushRelease (.jet ((x.toJet n K).add (y.toJet n K) n K)) i j
  | .sub i j => do let x←s.lookup i; let y←s.lookup j; let z:= (y.toJet n K).scale S ⟨-S,-S⟩ n K; s.pushRelease (.jet ((x.toJet n K).add z n K)) i j
  | .mul i j => do
      let x←s.lookup i; let y←s.lookup j
      match x,y with
      | .scalar x,.scalar y=>s.pushRelease (.scalar (DyadicIvl.mul S x y)) i j
      | .scalar c,.jet y=>s.pushRelease (.jet (y.scale S c n K)) i j
      | .jet x,.scalar c=>s.pushRelease (.jet (x.scale S c n K)) i j
      | .jet x,.jet y=>
        if h:s.fresh<K then
          let f:Fin K:=⟨s.fresh,h⟩
          let ok:=s.val.all (fun o=>match o with
            | some (.jet z) => (match z.k[f.val]? with
                | some t=>t.lo==0 && t.hi==0
                | none=>false)
            | _=>true)
          if ok then ({s with fresh:=s.fresh+1}).pushRelease (.jet (x.mulAt y S n K f)) i j else none
        else none

def runGraph (S:ℤ) (n K:ℕ) (inputs:Array FrozenDyadicJet) (ops:Array GraphOp) (refs:Array ℕ):Option GraphState :=
 ops.foldlM (graphStep S n K inputs) ⟨#[],refs,0⟩
end ChapterSixVolume
