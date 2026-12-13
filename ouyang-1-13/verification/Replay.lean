import Lean.Replay
import Lean.Util.FoldConsts

/-!
Proje dışındaki bağımlılıkları bir kez yükler. Yerel modüller için en özel
derleme katmanını okur ve bildirimleri bağımlılık sırasıyla çekirdeğe gönderir.
Bu aracın kendisi ana teorem tarafından içe aktarılmaz.
-/
open Lean

def moduleData (name : Name) : IO ModuleData := do
  let object ← findOLean name
  let mut paths := #[object]
  for level in [OLeanLevel.server,OLeanLevel.private] do
    let file := level.adjustFileName object
    if ← file.pathExists then paths := paths.push file
  let parts ← readModuleDataParts paths
  let some (data,_) := parts.back? | throw <| IO.userError s!"Modül boş {name}"
  return data

def readInputs (root : Name) : IO (Std.HashMap Name ModuleData × Array Import) := do
  let mut localData : Std.HashMap Name ModuleData := {}
  let mut base : NameSet := {}
  let mut pending := [root]
  while !pending.isEmpty do
    let some name := pending.head? | break
    pending := pending.drop 1
    if localData.contains name then continue
    let data ← moduleData name
    localData := localData.insert name data
    for dep in data.imports do
      if Name.isPrefixOf `Ouyang dep.module then
        pending := dep.module :: pending
      else
        base := base.insert dep.module
  return (localData,base.toList.toArray.map (fun n => {module := n}))

def replayModules (root : Name) : IO Unit := do
  let (data,bases) ← readInputs root
  let base ← importModules bases {} 0
  let mut env := base.toKernelEnv
  let mut verified : NameSet := {}
  let mut todo := data.toList
  let mut count := 0
  let mut skipped := 0
  let mut theorems := 0
  let mut distinct : NameSet := {}
  while !todo.isEmpty do
    let mut later := []
    for (name,info) in todo do
      if info.imports.any (fun dep => data.contains dep.module && !verified.contains dep.module) then
        later := (name,info) :: later
        continue
      let mut constants : Std.HashMap Name ConstantInfo := {}
      for ci in info.constants do
        if ci.isUnsafe || ci.isPartial then
          if ci matches .thmInfo _ then throw <| IO.userError s!"Yeniden denetlenemeyen teorem {ci.name}"
          IO.println s!"Çekirdek dışı yardımcı {ci.name}"
          skipped := skipped + 1
          continue
        if ci.getUsedConstantsAsSet.contains `sorryAx then
          throw <| IO.userError s!"Eksik ispat {ci.name}"
        match ci with
        | .axiomInfo _ => throw <| IO.userError s!"Yerel aksiyom {ci.name}"
        | .thmInfo _ =>
          theorems := theorems+1
          distinct := distinct.insert ci.name
        | _ => pure ()
        constants := constants.insert ci.name ci
      env ← env.replay constants
      count := count + constants.size
      verified := verified.insert name
      IO.println s!"{name}  {constants.size}"
      (← IO.getStdout).flush
    if todo.length == later.length then throw <| IO.userError "Bağımlılık döngüsü"
    todo := later.reverse
  if root == `Ouyang then
    for name in [`Ouyang.ouyang_1_13,`Ouyang.ouyang_function,`Ouyang.literal_fails,
                  `Ouyang.sharp_for_sizes,`Ouyang.bound_iff,`Ouyang.ouyang_explicit,
                  `Ouyang.ouyang_explicit_iff,`Ouyang.exact_minimum,
                  `Ouyang.lev_seventeen,`Ouyang.lev_family,`Ouyang.coefficient_failure,
                  `Ouyang.coefficient_iff] do
      unless (env.find? name).isSome do
        throw <| IO.userError s!"Beklenen teorem yok {name}"
  IO.println s!"Modül {data.size}, bildirim {count}, teorem {theorems}, farklı teorem adı {distinct.toList.length}, hesaplama yardımcısı {skipped}"

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let root := (args.head?.getD "Ouyang").toName
  unless Name.isPrefixOf `Ouyang root do
    throw <| IO.userError "Yalnızca Ouyang modülleri kabul edilir."
  replayModules root
