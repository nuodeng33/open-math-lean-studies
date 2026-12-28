import Ch10Closure.ODIntervalLists
namespace Ch10Closure.OneDirection
open ChapterSixVolume Ch10Closure.PromotionFullRank
def iL (z:List Ivl):List Ivl:=iAdd (iAdd (iX 4) (iScale ih.neg (iX 2))) (iScale (z.getD 0 iz) (iX 1))
def iH (z:List Ivl):List Ivl:=iAdd (iX 8) (iForm (iSlice z 1 6) ([6,5,4,3,2,1].map iX))
def iT (z:List Ivl):List Ivl:=iMul (iH z) (iL z)
def iU (z:List Ivl):List (List Ivl):=[iH z,iX 4,iX 2,iX 1]
def iV (z:List Ivl):List (List Ivl):=iT z::(iU z++[iX 0])
def iLow : List (List Ivl):=[6,5,4,3,2,1,0].map iX
def iLeft (z:List Ivl):List Ivl:=iAdd (iT z) (iForm (iSlice z 7 4) (iU z))
def iRight (z:List Ivl):List Ivl:=iAdd (iT z) (iForm (iSlice z 11 4) (iU z))
def iA (z:List Ivl):List Ivl:=iMul (iLeft z) (iRight z)
def iC (z:List Ivl):List Ivl:=iForm (iSlice z 16 7) iLow
def iG (z:List Ivl):List Ivl:=iAdd (iAdd (iMul (iMul (iH z) (iH z)) (iAdd (iL z) [z.getD 15 iz])) (iMul (iH z) (iC z))) (iForm (iSlice z 23 7) iLow)
def iF (z:List Ivl):List Ivl:=iAdd (iAdd (iA z) (iScale (z.getD 30 iz) (iG z))) (iForm (iSlice z 31 6) (iV z))
def iY (z:List Ivl):List Ivl:=iAdd (iMul (iF z) (iG z)) (iForm (iSlice z 37 6) (iV z))
 theorem iXB_sound (l:List Nat):LLH (l.map iX) (l.map (odX:Nat→List ℝ)):=by
  induction l with | nil=>exact List.Forall₂.nil | cons a l ih=>exact List.Forall₂.cons (iX_sound a) ih
 variable {z:List Ivl} {x:List ℝ}
 theorem iL_sound (h : LH z x) : LH (iL z) (odL x (1/2)):=
  iAdd_sound (iAdd_sound (iX_sound 4) (iScale_sound (ineg_sound ih_sound) (iX_sound 2))) (iScale_sound (lhGet h 0) (iX_sound 1))
 theorem iH_sound (h : LH z x) : LH (iH z) (odH x):=iAdd_sound (iX_sound 8) (iForm_sound (iSlice_sound h 1 6) (iXB_sound [6,5,4,3,2,1]))
 theorem iT_sound (h : LH z x) : LH (iT z) (odT x (1/2)):=iMul_sound (iH_sound h) (iL_sound h)
 theorem iU_sound (h : LH z x) : LLH (iU z) (odU x):=
  List.Forall₂.cons (iH_sound h) (List.Forall₂.cons (iX_sound 4) (List.Forall₂.cons (iX_sound 2) (List.Forall₂.cons (iX_sound 1) List.Forall₂.nil)))
 theorem iV_sound (h : LH z x) : LLH (iV z) (odV x (1/2)):=List.Forall₂.cons (iT_sound h) (List.rel_append (iU_sound h) (List.Forall₂.cons (iX_sound 0) List.Forall₂.nil))
 theorem iLow_sound : LLH iLow (odLow:List (List ℝ)):=iXB_sound [6,5,4,3,2,1,0]
 theorem iLeft_sound (h : LH z x) : LH (iLeft z) (odLeft x (1/2)):=iAdd_sound (iT_sound h) (iForm_sound (iSlice_sound h 7 4) (iU_sound h))
 theorem iRight_sound (h : LH z x) : LH (iRight z) (odRight x (1/2)):=iAdd_sound (iT_sound h) (iForm_sound (iSlice_sound h 11 4) (iU_sound h))
 theorem iA_sound (h : LH z x) : LH (iA z) (odA x (1/2)):=iMul_sound (iLeft_sound h) (iRight_sound h)
 theorem iC_sound (h : LH z x) : LH (iC z) (odC x):=iForm_sound (iSlice_sound h 16 7) iLow_sound
 theorem iG_sound (h : LH z x) : LH (iG z) (odG x (1/2)):=iAdd_sound (iAdd_sound (iMul_sound (iMul_sound (iH_sound h) (iH_sound h)) (iAdd_sound (iL_sound h) (List.Forall₂.cons (lhGet h 15) List.Forall₂.nil))) (iMul_sound (iH_sound h) (iC_sound h))) (iForm_sound (iSlice_sound h 23 7) iLow_sound)
 theorem iF_sound (h : LH z x) : LH (iF z) (odF x (1/2)):=iAdd_sound (iAdd_sound (iA_sound h) (iScale_sound (lhGet h 30) (iG_sound h))) (iForm_sound (iSlice_sound h 31 6) (iV_sound h))
 theorem iY_sound (h : LH z x) : LH (iY z) (odY x (1/2)):=iAdd_sound (iMul_sound (iF_sound h) (iG_sound h)) (iForm_sound (iSlice_sound h 37 6) (iV_sound h))
#print axioms iY_sound
end Ch10Closure.OneDirection
