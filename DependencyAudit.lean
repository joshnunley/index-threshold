import Statements

/-! Audit the transitive dependencies of each endpoint independently. -/
open Lean
run_cmd do
  let env ← getEnv
  let targets : List (Name × List Name) := [
    (``RateCut.broadcast_iff, [``RateCut.Broadcast.possible, ``RateCut.Possible.broadcast, ``RateCut.Store.cover]),
    (``RateCut.contract, [``RateCut.Limit.contract, ``RateCut.Limit.restrict, ``RateCut.Possible.limit, ``RateCut.thinAll, ``RateCut.regularize]),
    (``RateCut.Clones.equiv, [``RateCut.Clones.up, ``RateCut.Clones.down, ``RateCut.Clones.mask_large, ``RateCut.tables, ``RateCut.contract]),
    (``RateCut.Clones.frame, [``RateCut.validAt]),
    (``RateCut.Half.down, [``RateCut.half_bound, ``RateCut.Half.hide_cap, ``RateCut.Half.payload, ``RateCut.contract]),
    (``RateCut.Half.lift, [``RateCut.Half.chart, ``RateCut.Half.Chart.send_valid, ``RateCut.Half.Chart.test_decode, ``RateCut.Half.Chart.sim_decode, ``RateCut.Half.Chart.separate_decode]),
    (``RateCut.Board.sixToThree_iff, [``RateCut.Board.doubleAt_iff, ``RateCut.Board.unicast_iff, ``RateCut.Half.down, ``RateCut.Half.lift]),
    (``RateCut.Board.integer_iff, [``RateCut.Board.core_iff, ``RateCut.Board.repeat_iff, ``RateCut.Board.reduce_iff, ``RateCut.Board.pad_iff, ``RateCut.Half.down, ``RateCut.Half.lift, ``RateCut.Clones.equiv]),
    (``RateCut.Board.integer_low, [``RateCut.Board.unicast_low]),
    (``Threshold.aligned_iff, [``Threshold.paint_of_rank, ``Threshold.paint_valid, ``RateCut.Possible.limit]),
    (``Threshold.below_iff, [``RateCut.Possible.limit, ``RateCut.Box.Meets.one]),
    (``RateCut.Fraction.penny, [``RateCut.Fraction.refineCap, ``RateCut.Fraction.Cap.join, ``RateCut.Fraction.Cap.join_low, ``RateCut.Fraction.path, ``RateCut.Fraction.arms]),
    (``RateCut.Fraction.Pattern.certificate, [``RateCut.Fraction.pull]),
    (``RateCut.Fraction.Site.down, [``RateCut.Fraction.Pattern.certificate, ``RateCut.Fraction.Site.data, ``RateCut.Fraction.Site.tight, ``RateCut.Fraction.Site.line, ``RateCut.Fraction.Site.anchor, ``RateCut.contract]),
    (``RateCut.Fraction.Site.low, [``RateCut.Fraction.Site.tight, ``RateCut.Fraction.Pattern.certificate]),
    (``RateCut.Fraction.Layout.up, [``RateCut.Fraction.Layout.valid, ``RateCut.Fraction.cost]),
    (``Threshold.Repair.tolerance, []),
    (``Threshold.Repair.cost, [``Threshold.Repair.encoder, ``Threshold.Repair.decode, ``Threshold.Repair.cut, ``Threshold.Repair.trim, ``Threshold.Repair.sup_width]),
    (``RateCut.Fraction.Site.up, [``RateCut.Fraction.Layout.up, ``RateCut.Fraction.Site.roof, ``RateCut.Fraction.Site.Roof.sheltered, ``RateCut.Fraction.Site.Roof.row_route, ``RateCut.Fraction.arrange, ``RateCut.Fraction.Frames.extend]),
    (``RateCut.Board.interior_iff, [``RateCut.Board.integer_iff, ``RateCut.Fraction.Site.up, ``RateCut.Fraction.Site.down, ``RateCut.Fraction.penny]),
    (``RateCut.Graph.shift_iff, [``RateCut.Graph.plus_iff]),
    (``RateCut.Board.universal_iff, [``RateCut.Board.integer_iff, ``RateCut.Board.interior_iff, ``RateCut.Fraction.Site.up, ``RateCut.Fraction.Site.down, ``RateCut.Fraction.penny, ``RateCut.Graph.shift_iff, ``RateCut.Board.repeat_iff, ``RateCut.Half.down, ``RateCut.Half.lift, ``RateCut.Clones.equiv, ``RateCut.thinAll, ``RateCut.contract]),
    (``RateCut.Board.universal_low, [``RateCut.Board.interior_low, ``RateCut.Board.integer_low, ``RateCut.Graph.shift_iff])]
  for (root, requirements) in targets do
    let axioms ← collectAxioms root
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
    let mut todo := [root]
    let mut seen : NameSet := {}
    let mut count : Nat := 0
    while !todo.isEmpty do
      let n := todo.head!
      todo := todo.tail!
      if seen.contains n then continue
      seen := seen.insert n
      let some idx := env.getModuleIdxFor? n | continue
      let mod := env.header.moduleNames[idx]!
      unless (`Threshold).isPrefixOf mod do continue
      count := count + 1
      let c ← getConstInfo n
      for dep in c.getUsedConstantsAsSet do
        todo := dep :: todo
    for n in requirements do
      unless seen.contains n do throwError "{root} missing expected dependency {n}"
    logInfo m!"checked {count} project constants for {root}, axioms {axioms}"
