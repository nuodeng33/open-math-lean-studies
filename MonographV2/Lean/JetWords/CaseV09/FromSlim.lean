import JetWords.Slim.Passage
import JetWords.Slim.V09.Data

namespace JetWords.CaseV09
def m : Layout := Slim.V09.m
def d : Test := Slim.V09.d.lift
def xs : Array Input := Slim.V09.xs.map Slim.Input.lift

theorem from_checked
    (ok : Slim.accepts Slim.V09.m Slim.V09.xs Slim.sevenCubeOps Slim.sevenCubeEnds Slim.V09.d = true) :
    accepts m xs ChapterSixVolume.sevenCubeOps ChapterSixVolume.sevenCubeEnds d = true :=
  Slim.cube_transfer ok

#print axioms from_checked
end JetWords.CaseV09
