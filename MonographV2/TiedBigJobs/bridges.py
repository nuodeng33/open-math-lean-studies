"""Deterministic Lean bridges from the actual raw inputs. No proof is assumed."""
from words import *
BRIDGE='TiedBig.Bridge'
ENDPOINT='TiedBig.All'
BASE='MultiplicationBudget.BReflection.'
def case_module(k):return 'TiedBig.Case'+k
def name(k):return NAMESPACE+'.unit'+k
def old_prefix(k):return ('CF'if k in ('002','003')else 'NW')+k
def old_orig(k):return old_prefix(k)+('.Original'if k in ('002','003')else '.Prepare')
def old_namespace(k):return BASE+(''if k in ('002','003')else 'TransferWide.')+'System'+k
def old_name(k):return old_namespace(k)+'.sys'+k+'_reflection_balanced_complete_'+TAG[k][1]+'_unit_ideal'
def original(k,text):
 h=re.findall(r'^def orig : List ℕ := \[([^\]]*)\]',text,re.M)
 require(len(h)==1,'one source list '+k)
 return [w.strip()for w in h[0].split(',')]
def narrowed(k):return k in ('002','003')
GENERIC="""module
public import TiedBig.Words
public import BReflection.TransferWideSoundness

/- The two input formats decode different bit widths. They share the
   same list of exponents and coefficients for the five systems here. -/
@[expose] public section
namespace MultiplicationBudget.BReflection.TiedBig
set_option maxHeartbeats 0
set_option maxRecDepth 30000

theorem sameKey (n k i z : ℕ) :
    TransferWide.mkeyToMvPolyAux 31 n k i z = mkeyToMvPolyAux 31 n k i z := by
  induction k generalizing i z with
  | zero => simp only [TransferWide.mkeyToMvPolyAux, mkeyToMvPolyAux]
  | succ k ih =>
    simp only [TransferWide.mkeyToMvPolyAux, mkeyToMvPolyAux, ih]

theorem samePolynomial (n : ℕ) (ps : List (ℕ × ℕ)) :
    TransferWide.spolyToMvPoly 31 n ps = spolyToMvPoly 31 n ps := by
  induction ps with
  | nil => simp only [TransferWide.spolyToMvPoly, spolyToMvPoly]
  | cons a ps ih =>
    obtain ⟨m,c⟩ := a
    simp only [TransferWide.spolyToMvPoly, spolyToMvPoly, TransferWide.mkeyToMvPoly,
      mkeyToMvPoly, sameKey, ih]

theorem transfer (n : ℕ) (before after : List ℕ)
    (read : ℕ → List (ℕ × ℕ))
    (toPoly : List (ℕ × ℕ) → MvPolynomial (Fin n) (ZMod 31))
    (he : before.map read = after.map (unpackSPoly 512))
    (hp : ∀ ps, toPoly ps = spolyToMvPoly 31 n ps)
    (h : (1 : MvPolynomial (Fin n) (ZMod 31)) ∈
      Ideal.span {g | ∃ raw ∈ before, g = toPoly (read raw)}) :
    (1 : MvPolynomial (Fin n) (ZMod 31)) ∈ rawIdeal 31 n 512 after := by
  have hle : Ideal.span {g | ∃ raw ∈ before, g = toPoly (read raw)} ≤ rawIdeal 31 n 512 after := by
    unfold rawIdeal
    apply Ideal.span_mono
    rintro g ⟨u,hu,rfl⟩
    have hm : read u ∈ before.map read := List.mem_map_of_mem hu
    rw [he] at hm
    obtain ⟨v,hv,e⟩ := List.mem_map.mp hm
    exact ⟨v,hv,by rw [e,hp]⟩
  exact hle h

#print axioms samePolynomial
#print axioms transfer
"""
def bridge(doc,words):
 text=GENERIC
 for k,(n,tag)in TAG.items():
  narrow=narrowed(k)
  d=''if narrow else 'TransferWide.'
  originals=words[k]
  require([decode(s,n,64 if narrow else 80)for s in originals]==[decode(s,n,64)for s in doc[k]['raw']],'input agreement '+k)
  agree='(fun _ => rfl)'if narrow else f'(samePolynomial {n})'
  text+=f"""
/-- Original {64 if narrow else 80}-bit words of {old_orig(k)}. -/
def prior{k} : List ℕ := [
"""+',\n'.join('  '+w for w in originals)+f"""]

theorem decoded{k} : prior{k}.map ({d}unpackSPoly 2502) =
    rows{k}.map (unpackSPoly 512) := by decide +kernel

theorem from{k} (h : (1 : MvPolynomial (Fin {n}) (ZMod 31)) ∈
    Ideal.span {{g | ∃ raw ∈ prior{k}, g = {d}spolyToMvPoly 31 {n} ({d}unpackSPoly 2502 raw)}}) :
    {target(k)} :=
  transfer {n} prior{k} rows{k} ({d}unpackSPoly 2502)
    ({d}spolyToMvPoly 31 {n}) decoded{k} {agree} h

#print axioms decoded{k}
#print axioms from{k}
"""
 return (text+'\nend '+NAMESPACE+'\n').encode('utf8')
def terminal(k):
 return f"""module
public import TiedBig.Words
import TiedBig.Bridge
import {old_prefix(k)}.Final

namespace {NAMESPACE}
set_option maxHeartbeats 0
set_option maxRecDepth 30000

private theorem origin{k} : prior{k} = {old_namespace(k)}.orig := rfl

public theorem unit{k} : {target(k)} := by
  apply from{k}
  rw [origin{k}]
  exact {old_name(k)}

#print axioms unit{k}
end {NAMESPACE}
""".encode('utf8')
def join():
 lines=['module','public import TiedBig.Words']+['public import '+case_module(k)for k in TAG]
 lines+=['','namespace '+NAMESPACE,'','public theorem allUnits : Units :=',
     '  ⟨'+', '.join('unit'+k for k in TAG)+'⟩','','#print axioms allUnits','end '+NAMESPACE,'']
 return '\n'.join(lines).encode('utf8')
def build(doc,words):
 return {INPUT:header(doc),BRIDGE:bridge(doc,words),**{case_module(k):terminal(k)for k in TAG},ENDPOINT:join()}
if __name__=='__main__':
 ch=HERE.parent.parent
 doc,summary=verify((HERE/'tied_big_words.json').read_bytes(),(ch/'original/ReviewB/bases.json.xz').read_bytes())
 words={k:original(k,(ch/'src'/destination(old_orig(k))).read_text(encoding='utf8'))for k in TAG}
 for m,b in build(doc,words).items():
  pin(HERE/'Lean'/destination(m),b);print(m,digest(b))
