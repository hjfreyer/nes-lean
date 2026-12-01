import NES.Console

/-! # Running with unknown inputs

When some buttons are not known, a frame can end in more than one way: each branch the
game takes on an unknown flag is a decision. `explore` runs the frame once for every
sequence of decisions that can occur, and `merge` folds results that differ only in data
into one state whose differing bits are unknown. Nothing here enumerates inputs: a frame
in which the game never branches on an unknown bit is run exactly once. -/

namespace NES

namespace Console

/-- Fold two states into one. Only the data path is folded; the result is meaningful when
the two states agree everywhere else, which `joinable` checks. -/
def joinData (a b : Console) : Console :=
  let j (x y : MByte) := x.join y
  let ram : ByteArray × ByteArray := Id.run do
    let mut val := a.mem.internalRam
    let mut unk := a.mem.ramUnk
    for i in [0:0x800] do
      let m := j ⟨a.mem.internalRam[i]!, a.mem.ramUnk[i]!⟩ ⟨b.mem.internalRam[i]!, b.mem.ramUnk[i]!⟩
      val := val.set! i m.val
      unk := unk.set! i m.unk
    return (val, unk)
  let pad (x y : Controller) : Controller :=
    { x with stateBuffer := j x.stateBuffer y.stateBuffer, pressed := j x.pressed y.pressed }
  { a with
    cpu := { a.cpu with a := j a.cpu.a b.cpu.a, x := j a.cpu.x b.cpu.x, y := j a.cpu.y b.cpu.y,
                        ps := j a.cpu.ps b.cpu.ps }
    mem := { a.mem with internalRam := ram.1, ramUnk := ram.2, openBus := j a.mem.openBus b.mem.openBus }
    ctl := { a.ctl with pad1 := pad a.ctl.pad1 b.ctl.pad1, pad2 := pad a.ctl.pad2 b.ctl.pad2 } }

/-- Do the two states agree on everything outside the data path? Folding is symmetric on
the data path and keeps the rest of its first argument, so this compares the rest. -/
def joinable (a b : Console) : Bool := joinData a b == joinData b a

/-- Add a state to a list, folding it into the first one it agrees with. -/
def merge (s : Console) : List Console → List Console
  | [] => [s]
  | t :: rest => if joinable t s then joinData t s :: rest else t :: merge s rest

/-- Run one frame for every sequence of decisions. `todo` holds the scripts still to try,
`fuel` bounds the number of runs. `none` means the run got stuck on something other than
a decision, or the fuel ran out. -/
def explore (inp : Input) (s : Console) : Nat → List (List Bool) → List Console → Option (List Console)
  | _, [], acc => some acc
  | 0, _ :: _, _ => none
  | fuel + 1, script :: todo, acc =>
    let r := runFrame inp { s with script := script }
    if r.wantsAnswer then
      explore inp s fuel ((script ++ [false]) :: (script ++ [true]) :: todo) acc
    else if r.stuck.isSome then none
    else explore inp s fuel todo (merge r acc)

/-- One frame from each of a list of states. -/
def frameAll (inp : Input) (fuel : Nat) : List Console → List Console → Option (List Console)
  | [], acc => some acc
  | s :: rest, acc =>
    match explore inp s fuel [[]] acc with
    | none => none
    | some acc => frameAll inp fuel rest acc

/-- `n` frames with the same (partly unknown) input, checking `ok` after each. Returns the
states after the last frame. -/
def framesAll (inp : Input) (fuel : Nat) (ok : Console → Bool) : Nat → List Console → Option (List Console)
  | 0, ss => some ss
  | n + 1, ss =>
    match frameAll inp fuel ss [] with
    | none => none
    | some ss => if ss.all ok then framesAll inp fuel ok n ss else none

end Console

end NES
