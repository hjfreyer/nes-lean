import NES.Proof.BlindFrame

/-!
# The states inside a frame are the states of the run

`Console.frameStates`, `runFrameStates` and `playStates` (in the specification) list the
console before each instruction of a run. Here: the list really is that run. Its `i`-th
entry is the start state after `i` instructions, and the frame loop ends in the state
after as many instructions as the list is long.
-/

namespace NES

namespace Console

/-- The `i`-th state of a frame is the first one after `i` instructions. -/
theorem frameStates_getElem? (frame : UInt32) : ∀ (fuel : Nat) (s : Console) (i : Nat) (c : Console),
    (frameStates frame fuel s)[i]? = some c → c = (Cpu.execs i s).2
  | 0, _, _, _, h => by simp [frameStates] at h
  | fuel + 1, s, i, c, h => by
    unfold frameStates at h
    split at h
    · cases i with
      | zero => simp at h; exact h.symm
      | succ i =>
        rw [List.getElem?_cons_succ] at h
        rw [Cpu.execs_succ]
        exact frameStates_getElem? frame fuel _ i c h
    · simp at h

/-- The frame loop runs exactly the instructions the list names. -/
theorem frameLoop_eq_execs (frame : UInt32) : ∀ (fuel : Nat) (s : Console),
    (frameLoop frame fuel s).2 = (Cpu.execs (frameStates frame fuel s).length s).2
  | 0, _ => rfl
  | fuel + 1, s => by
    unfold frameStates
    by_cases h : s.hw.ppu.frameCount = frame
    · simp only [frameLoop, CM.bind_apply, getPpu_lift, h, beq_self_eq_true, ite_true, List.length_cons]
      rw [Cpu.execs_succ]
      exact frameLoop_eq_execs frame fuel _
    · have hb : (s.hw.ppu.frameCount == frame) = false := by simpa using h
      simp only [frameLoop, CM.bind_apply, getPpu_lift, hb, Bool.false_eq_true, ite_false, List.length_nil]
      rfl

/-- Every state listed for a frame is reached from the frame's start by running
instructions, after the input for the frame is set. -/
theorem mem_runFrameStates {inp : Input} {s c : Console} (h : c ∈ runFrameStates inp s) :
    ∃ n, c = (Cpu.execs n (setNext inp s).2).2 := by
  obtain ⟨i, hi⟩ := List.getElem?_of_mem h
  exact ⟨i, frameStates_getElem? _ _ _ _ _ hi⟩

/-- A frame ends where its listed instructions end, the APU's end-of-frame work aside. -/
theorem runFrame_eq_states (inp : Input) (s : Console) :
    runFrame inp s =
      (liftHw Apu.endFrame (Cpu.execs (runFrameStates inp s).length (setNext inp s).2).2).2 := by
  rw [runFrame_eq, frameLoop_eq_execs]
  rfl

/-- A state listed for a run belongs to one of its frames: the run splits into the frames
played before it, and the frame that lists it. -/
theorem mem_playStates : ∀ {pads : List UInt8} {s c : Console}, c ∈ playStates s pads →
    ∃ (done : List UInt8) (b : UInt8) (rest : List UInt8), pads = done ++ b :: rest ∧
      c ∈ runFrameStates { pad1 := b } (play s done)
  | [], _, _, h => by simp [playStates] at h
  | b :: r, s, c, h => by
    unfold playStates at h
    rcases List.mem_append.mp h with h | h
    · exact ⟨[], b, r, rfl, h⟩
    · obtain ⟨done, b', rest, e, hc⟩ := mem_playStates h
      exact ⟨b :: done, b', rest, by rw [e]; rfl, hc⟩

end Console

end NES
