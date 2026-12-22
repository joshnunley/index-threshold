import Programs.Emit

namespace RateCut.Cert.DiagramCode
open Primrec
open scoped Classical
noncomputable section

def localRows (c : Data) := nodes.flatMap fun i => rowList (labels c) (atNode c i)
def globalRows (c : Data) := [false,true].flatMap fun z => rowList (labels c) (allData z)
def sumRows (c : Data) := nodes.map fun i => entry (labels c) (1,i) (spread i)
def portRows (c : Data) := c.2.2.1.map fun r => entry (labels c) (1,r.2.1) (byPort c r)
def squareRows (c : Data) := c.2.2.2.map fun r => entry (labels c) (1,0) (bySquare r)
def pairRow (c : Data) := entry (labels c) (0,c.2.1.2.2) (byPair c)
def assemble (c : Data) := localRows c ++ (globalRows c ++ (sumRows c ++
  (portRows c ++ (squareRows c ++ [pairRow c]))))
def table (c : Data) := Fold.pack (labels c) (assemble c)

theorem table_primitive : Primrec table := by
  have a : Primrec localRows := list_flatMap (const nodes) (show Primrec₂
    (fun c => fun i => rowList (labels c) (atNode c i)) from
      prows (plabels.comp fst) (patNode (fst.comp fst) (snd.comp fst) snd))
  have b : Primrec globalRows := list_flatMap (const [false,true]) (show Primrec₂
    (fun c => fun z => rowList (labels c) (allData z)) from
      prows (plabels.comp fst) (pallData (snd.comp fst) snd))
  have d : Primrec sumRows := list_map (const nodes) (show Primrec₂
    (fun c => fun i => entry (labels c) (1,i) (spread i)) from
      pentry (plabels.comp fst) ((const 1).pair snd) (pspread (snd.comp fst) snd))
  have g : Primrec portRows := list_map (fst.comp (snd.comp snd)) (show Primrec₂
    (fun c => fun r : Four => entry (labels c) (1,r.2.1) (byPort c r)) from
      pentry (plabels.comp fst) ((const 1).pair (fst.comp (snd.comp snd)))
        (pbyPort (fst.comp fst) (snd.comp fst) snd))
  have j : Primrec squareRows := list_map (snd.comp (snd.comp snd)) (show Primrec₂
    (fun c => fun r => entry (labels c) (1,0) (bySquare r)) from
      pentry (plabels.comp fst) (const (1,0)) (pbySquare (snd.comp fst) snd))
  have k : Primrec pairRow := pentry plabels
    ((const 0).pair (snd.comp (snd.comp (fst.comp snd)))) (pbyPair fst snd)
  exact Fold.ppack.comp plabels (list_append.comp a (list_append.comp b
    (list_append.comp d (list_append.comp g (list_append.comp j (singleton k))))))
end
end RateCut.Cert.DiagramCode
