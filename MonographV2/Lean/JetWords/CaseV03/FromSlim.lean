import JetWords.Slim.Passage
import JetWords.Slim.V03.Data

namespace JetWords.CaseV03
def m : Layout := Slim.V03.m
def d : Test := Slim.V03.d.lift
def xs : Array Input := Slim.V03.xs.map Slim.Input.lift

theorem from_checked
    (ok : Slim.accepts Slim.V03.m Slim.V03.xs Slim.sevenCubeOps Slim.sevenCubeEnds Slim.V03.d = true) :
    accepts m xs ChapterSixVolume.sevenCubeOps ChapterSixVolume.sevenCubeEnds d = true :=
  Slim.cube_transfer ok

#print axioms from_checked
end JetWords.CaseV03
