module

public import NES.Spec.Cpu

@[expose] public section

/-!
# The console (`NesConsole`, and the frame loop of `Emulator`)

Power-on, the reset button, and running one video frame at a time.

A person acts on the console through `Input`: the two pads and the reset and power
buttons. As in Mesen, the console samples the input once per frame, when the PPU
reaches scanline 241, and once more right after a power-on or a reset. A frame ends when
the PPU reaches scanline 240, so the first frame after power-on or reset is short and
samples nothing.
-/

namespace NES

namespace Console

/-- The person now holds `inp`. -/
def setNext (inp : Input) : CM Unit :=
  modify fun s => match s with
    | ⟨hw, regs, bus, ram, held⟩ => ⟨hw, regs, bus, ram, { held with next := inp }⟩

/-- Sample `inp` now (`BaseControlManager::UpdateInputState`). -/
def pollInput (inp : Input) : CM Unit := do
  setNext inp
  Ppu.updateInputState
  Cpu.sampleHeld

/-- Switch the console on (`NesConsole::LoadRom`), and sample `inp` as Mesen does before
the first frame. `cart` must have been built with the same `pw`. -/
def powerOn (cart : Cartridge) (pw : PowerOn := {}) (cfg : Config := {}) (inp : Input := {}) : Console :=
  let s : Console := {
    hw := { cfg := cfg, cart := cart, ppu := Ppu.powerOn pw }
    ram := pw.internalRam }
  let run : CM Unit := do
    Ppu.reset false
    Apu.reset false
    Cpu.reset false pw.ppuOffset pw.cpuOffset
    pollInput inp
  (run s).2

/-- Press the reset button (`NesConsole::Reset`), and sample `inp` as Mesen does right
after. The cartridge, the RAM and the pads keep their state. -/
def softReset (inp : Input := {}) (ppuOffset : UInt8 := 1) (cpuOffset : UInt8 := 0) (s : Console) : Console :=
  let run : CM Unit := do
    Ppu.reset true
    Apu.reset true
    Cpu.reset true ppuOffset cpuOffset
    pollInput inp
    modCtl fun c => { c with lagCounter := 0 }
  (run s).2

/-- Run instructions until the PPU's frame counter moves. No frame is longer than 29,781
CPU cycles and no instruction is shorter than one cycle, so the fuel never runs out. -/
def frameLoop (frame : UInt32) : Nat → CM Unit
  | 0 => pure ()
  | fuel + 1 => do
    if (← getPpu).frameCount == frame then
      Cpu.exec
      frameLoop frame fuel

/-- `NesConsole::RunFrame`: run to the end of the current picture. `inp` is what the
person holds during this frame; it is sampled at scanline 241. -/
def runFrame (inp : Input) (s : Console) : Console :=
  let run : CM Unit := do
    setNext inp
    frameLoop (← getPpu).frameCount 40000
    Apu.endFrame
  (run s).2

/-- Play frames with the given buttons on pad 1. -/
def play (s : Console) (pads : List UInt8) : Console :=
  pads.foldl (fun s b => runFrame { pad1 := b } s) s

/-! ## Inside a frame

`runFrame` and `play` give the state at the end of a frame. The definitions below name
the states in between, one per instruction, so that a statement can speak of every
instruction a run executes. `NESProof/SubFrame.lean` in glitchhunt proves that they follow the same
run. -/

/-- The states `frameLoop` passes through: the console before each instruction it runs,
in order. -/
def frameStates (frame : UInt32) : Nat → Console → List Console
  | 0, _ => []
  | fuel + 1, s =>
    if s.hw.ppu.frameCount == frame then s :: frameStates frame fuel (Cpu.exec s).2 else []

/-- The console before each instruction of the frame `runFrame inp s` runs. -/
def runFrameStates (inp : Input) (s : Console) : List Console :=
  let s := (setNext inp s).2
  frameStates s.hw.ppu.frameCount 40000 s

/-- The console before each instruction of `play s pads`, frame after frame. -/
def playStates : Console → List UInt8 → List Console
  | _, [] => []
  | s, b :: r => runFrameStates { pad1 := b } s ++ playStates (runFrame { pad1 := b } s) r

/-- One turn of Mesen's main loop: run a frame, then act on the reset and power buttons
if the frame sampled them as pressed. `inputs` is the stream of inputs in the order
Mesen samples them (the lines of a movie file); the result is what is left of it.
`fresh` is the cartridge as it is at power-on. -/
def advance (fresh : Cartridge) (pw : PowerOn) (inputs : List Input) (s : Console) : List Input × Console :=
  let polls := s.ctl.pollCounter
  let s := runFrame inputs.head! s
  let inputs := if s.ctl.pollCounter != polls then inputs.tail else inputs
  if s.held.resetPressed then
    (inputs.tail, softReset { inputs.head! with reset := false, power := false } 1 0 s)
  else if s.held.powerPressed then
    (inputs.tail, powerOn fresh pw s.cfg { inputs.head! with reset := false, power := false })
  else (inputs, s)

end Console

end NES
