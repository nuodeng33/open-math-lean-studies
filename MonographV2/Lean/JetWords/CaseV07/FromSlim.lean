import JetWords.Slim.Passage
import JetWords.Slim.V07.Data

namespace JetWords.CaseV07
def m : Layout := Slim.V07.m
def d : Test := Slim.V07.d.lift
def xs : Array Input := Slim.V07.xs.map Slim.Input.lift

theorem from_checked
    (ok : Slim.accepts Slim.V07.m Slim.V07.xs Slim.sevenCubeOps Slim.sevenCubeEnds Slim.V07.d = true) :
    accepts m xs ChapterSixVolume.sevenCubeOps ChapterSixVolume.sevenCubeEnds d = true :=
  Slim.cube_transfer ok

#print axioms from_checked
end JetWords.CaseV07
