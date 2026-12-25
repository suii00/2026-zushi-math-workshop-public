import LeanChecker

-- Replay a single module, including EdgeLoss itself without expanding the prefix.
#eval show IO Unit from do
  let some target ← IO.getEnv "REPLAY_MODULE"
    | throw <| IO.userError "missing REPLAY_MODULE"
  Lean.initSearchPath (← Lean.findSysroot)
  replayFromImports target.toName
  IO.println s!"replayed {target}"
