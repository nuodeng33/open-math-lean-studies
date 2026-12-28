import Ch10Closure.ODIntervalData
namespace Ch10Closure.OneDirection
open ChapterSixVolume
noncomputable section
def iSum (n:Nat) (f:Nat→Ivl):Ivl:=(List.range n).foldl (fun a j=>a.add (f j)) iz
def rSum (n:Nat) (f:Nat→ℝ):ℝ:=(List.range n).foldl (fun a j=>a+f j) 0
 theorem sumFold_sound {f:Nat→Ivl} {g:Nat→ℝ} (h:∀ j,SH (f j) (g j)) (l:List Nat) {A:Ivl} {a:ℝ} (ha:SH A a):
    SH (l.foldl (fun b j=>b.add (f j)) A) (l.foldl (fun b j=>b+g j) a):=by
  induction l generalizing A a with
  | nil=>exact ha
  | cons j l ih=>exact ih (DyadicIvl.add_holds ha (h j))
 theorem iSum_sound {f:Nat→Ivl} {g:Nat→ℝ} (n:Nat) (h:∀ j,SH (f j) (g j)):SH (iSum n f) (rSum n g):=sumFold_sound h (List.range n) iz_sound
 def iSub (a b:Ivl):Ivl:=a.add b.neg
 theorem iSub_sound {A B:Ivl} {a b:ℝ} (ha:SH A a) (hb:SH B b):SH (iSub A B) (a-b):=by simpa [iSub,sub_eq_add_neg] using DyadicIvl.add_holds ha (ineg_sound hb)
 def iHead (P:List Ivl) (d n:Nat):List Ivl:=(List.range n).map (fun j=>P.getD (d-j) iz)
 def rHead (P:List ℝ) (d n:Nat):List ℝ:=(List.range n).map (fun j=>P.getD (d-j) 0)
 theorem headMap_sound {P:List Ivl} {p:List ℝ} (h:LH P p) (d:Nat) (l:List Nat):LH (l.map (fun j=>P.getD (d-j) iz)) (l.map (fun j=>p.getD (d-j) 0)):=by
  induction l with | nil=>exact List.Forall₂.nil | cons a l ih=>exact List.Forall₂.cons (lhGet h (d-a)) ih
 theorem iHead_sound {P:List Ivl} {p:List ℝ} (h:LH P p) (d n:Nat):LH (iHead P d n) (rHead p d n):=headMap_sound h d (List.range n)
 def iDivMonic (A B:List Ivl):Nat→List Ivl
 | 0=>[]
 | n+1=>let R:=iDivMonic A B n; R++[iSub (A.getD n iz) (iSum n (fun j=>DyadicIvl.mul scaleI (R.getD (n-(j+1)) iz) (B.getD (j+1) iz)))]
 def rDivMonic (A B:List ℝ):Nat→List ℝ
 | 0=>[]
 | n+1=>let R:=rDivMonic A B n; R++[A.getD n 0-rSum n (fun j=>R.getD (n-(j+1)) 0*B.getD (j+1) 0)]
 theorem iDivMonic_sound {A B:List Ivl} {a b:List ℝ} (ha:LH A a) (hb:LH B b) (n:Nat):LH (iDivMonic A B n) (rDivMonic a b n):=by
  induction n with
  | zero=>exact List.Forall₂.nil
  | succ n ih=>
    exact List.rel_append ih (List.Forall₂.cons (iSub_sound (lhGet ha n) (iSum_sound n (fun j=>DyadicIvl.mul_holds scaleI_pos (lhGet ih (n-(j+1))) (lhGet hb (j+1))))) List.Forall₂.nil)
 def iRoot (A:List Ivl):Nat→List Ivl
 | 0=>[]
 | n+1=>if n=0 then [A.getD 0 iz] else let R:=iRoot A n; R++[DyadicIvl.mul scaleI ih (iSub (A.getD n iz) (iSum (n-1) (fun j=>DyadicIvl.mul scaleI (R.getD (j+1) iz) (R.getD (n-(j+1)) iz))))]
 def rRoot (A:List ℝ):Nat→List ℝ
 | 0=>[]
 | n+1=>if n=0 then [A.getD 0 0] else let R:=rRoot A n; R++[(1/2)*(A.getD n 0-rSum (n-1) (fun j=>R.getD (j+1) 0*R.getD (n-(j+1)) 0))]
 theorem iRoot_sound {A:List Ivl} {a:List ℝ} (ha:LH A a) (n:Nat):LH (iRoot A n) (rRoot a n):=by
  induction n with
  | zero=>exact List.Forall₂.nil
  | succ n hrec=>
    simp only [iRoot,rRoot]
    split
    · exact List.Forall₂.cons (lhGet ha 0) List.Forall₂.nil
    · exact List.rel_append hrec (List.Forall₂.cons (DyadicIvl.mul_holds scaleI_pos ih_sound (iSub_sound (lhGet ha n) (iSum_sound (n-1) (fun j=>DyadicIvl.mul_holds scaleI_pos (lhGet hrec (j+1)) (lhGet hrec (n-(j+1))))))) List.Forall₂.nil)
end
end Ch10Closure.OneDirection
