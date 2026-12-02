import NES.Proof.AbsSearch
import NES.Proof.RegionSound

/-! # Bytes that stay put, whatever the hardware does

A `Hunt` names some bytes of RAM and the values they should keep while a game sits in its
frame loop. `Hunt.check` searches for a chain of regions that shows it, one region per
turn of the frame loop, and checks what it found. `Hunt.sound`: if the check passes, the
bytes keep their values in every state the timing-free machine can reach within the limit
on NMIs, with any byte at all read from every device. -/

namespace NES

theorem zeros_get' (n i : Nat) (hi : i < n) : (ByteArray.mk (Array.replicate n (0 : UInt8)))[i]! = 0 := by
  have hs : i < (ByteArray.mk (Array.replicate n (0 : UInt8))).size := by simp [ByteArray.size, hi]
  rw [getElem!_pos _ i hs]
  simp [ByteArray.getElem_eq_getElem_data]

theorem zeros_size (n : Nat) : (ByteArray.mk (Array.replicate n (0 : UInt8))).size = n := by
  simp [ByteArray.size]

/-- Every byte tagged "known". -/
@[irreducible] def Abs.noTags : ByteArray := ByteArray.mk (Array.replicate 2048 0)

@[irreducible] def Abs.noSets : Array BSet := Array.replicate 2048 {}

theorem Abs.noTags_get (i : Nat) (hi : i < 2048) : Abs.noTags[i]! = 0 := by
  unfold Abs.noTags
  exact zeros_get' 2048 i hi

theorem Abs.noTags_size : Abs.noTags.size = 2048 := by
  unfold Abs.noTags
  exact zeros_size 2048

theorem Abs.noSets_size : Abs.noSets.size = 2048 := by
  unfold Abs.noSets
  exact Array.size_replicate

/-- The abstract state that stands for exactly `s`. -/
def Abs.ofSoft (s : Soft) : Abs where
  a := ⟨s.regs.a, none⟩
  x := ⟨s.regs.x, none⟩
  y := ⟨s.regs.y, none⟩
  sp := s.regs.sp
  pc := s.regs.pc
  ps := s.regs.ps
  ram := s.ram
  tag := Abs.noTags
  small := Abs.noSets
  nmiOn := s.nmiOn
  armed := s.armed
  hot := s.hot
  nmisMin := s.nmis
  pend := s.pend
  late := s.late
  polled := s.polled

theorem Abs.cellOk_known {A : Abs} {rr s : Soft} {i : Nat} (ht : A.tag[i]! = 0) (hr : s.ram[i]! = A.ram[i]!) :
    A.cellOk rr s i := by
  unfold Abs.cellOk
  rw [ht]
  simpa using hr

theorem Abs.ofSoft_holds (s rr : Soft) (h1 : s.ram.size = 2048) (h2 : s.irqOk = false) (h3 : s.dmc = false) :
    (Abs.ofSoft s).holds rr s :=
  ⟨rfl, rfl, by simp [Abs.ofSoft, AV.has], by simp [Abs.ofSoft, AV.has], by simp [Abs.ofSoft, AV.has],
   by simp [Abs.ofSoft], fun i hi => Abs.cellOk_known (A := Abs.ofSoft s) (Abs.noTags_get i hi) rfl, h1, h1, Abs.noTags_size,
   Abs.noSets_size, rfl, rfl, rfl, fun n hn => by simp [Abs.ofSoft] at hn, Nat.le_refl _, id, h2, id, id, h3⟩

/-- What to show about a game in its frame loop. -/
structure Hunt where
  /-- how many NMIs to follow -/
  limit : Nat
  /-- bytes of RAM and the values they must keep -/
  want : List (Nat × UInt8)
  /-- where the game waits for the next NMI -/
  idle : UInt16
  /-- a byte the NMI handler changes on every run (a frame counter) -/
  clock : Nat
  /-- routines to summarise instead of following call by call -/
  routines : List UInt16 := []
  /-- bytes to forget whenever an NMI may be taken (they only make states differ) -/
  forget : List Nat := []
  fuel : Nat := 2000000

namespace Hunt

def ok (H : Hunt) (A : Abs) : Bool :=
  A.nmisMin > H.limit || H.want.all fun p => A.tag[p.1]! == 0 && A.ram[p.1]! == p.2

/-- The region that starts at `F` stops when the game is back in its idle loop with the
clock changed. -/
def stopOf (H : Hunt) (F A : Abs) : Bool :=
  A.pc == H.idle && A.tag[H.clock]! == 0 && A.ram[H.clock]! != F.ram[H.clock]!

def keep (H : Hunt) : List Nat := H.want.map (·.1)

def policy (H : Hunt) : Policy := { Policy.careful with relax := Abs.forget H.forget }

/-- Summaries of the routines, as the search finds them. Nothing is assumed of them. -/
def cands (rom : ByteArray) (H : Hunt) (F : Abs) : List (Summary × List Abs) :=
  Region.findSums H.policy H.routines H.keep H.fuel
    { rom := rom, ok := H.ok, stop := H.stopOf F, limit := H.limit } F 16 []

/-- Search, then check everything the search found. The chain is two links longer than the
limit: the first NMI may be one the machine does not count, and the last link is past the
limit. -/
def check (rom : ByteArray) (H : Hunt) (F : Abs) : Bool :=
  let cands := H.cands rom F
  (cands.all fun p => p.1.keep == H.keep && p.1.check rom p.2 H.fuel) &&
  Region.chain rom H.ok H.limit (cands.map (·.1)) H.stopOf (Region.find H.policy H.routines H.fuel) H.fuel
    (H.limit + 3) F

/-- If the check passes from the state that stands for `s0`, then in every state the
machine reaches from `s0` within the limit on NMIs, the wanted bytes hold their values. -/
theorem sound (rom : ByteArray) (H : Hunt) {s0 : Soft} (hs : s0.ram.size = 2048) (hi : s0.irqOk = false)
    (hd : s0.dmc = false)
    (h : H.check rom (Abs.ofSoft s0) = true) :
    ∀ t, Soft.Reach rom s0 t → t.nmis ≤ H.limit → ∀ p ∈ H.want, p.1 < 2048 → t.ram[p.1]! = p.2 := by
  simp only [check, Bool.and_eq_true] at h
  obtain ⟨hc, hchain⟩ := h
  have hmem : ∀ U ∈ (H.cands rom (Abs.ofSoft s0)).map (·.1), U.keep = H.keep ∧ U.Valid rom := by
    intro U hU
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hU
    have := List.all_eq_true.mp hc p hp
    simp only [Bool.and_eq_true, beq_iff_eq] at this
    exact ⟨this.1, Summary.check_valid this.2⟩
  refine Region.chain_reach hchain (fun U hU => (hmem U hU).2)
    (fun t => ∀ p ∈ H.want, p.1 < 2048 → t.ram[p.1]! = p.2) ?_ ?_ (Abs.ofSoft_holds s0 s0 hs hi hd)
  · intro A rr t hok hA hlim p hp hlt
    simp only [ok, Bool.or_eq_true, decide_eq_true_eq] at hok
    rcases hok with hok | hok
    · have := hA.nmis
      omega
    · have := List.all_eq_true.mp hok p hp
      simp only [Bool.and_eq_true, beq_iff_eq] at this
      have hc := hA.cells p.1 hlt
      unfold Abs.cellOk at hc
      rw [this.1] at hc
      simp only [beq_self_eq_true, ↓reduceIte] at hc
      rw [hc, this.2]
  · intro U hU c t hPc hk p hp hlt
    rw [hk p.1 (by rw [(hmem U hU).1]; exact List.mem_map.mpr ⟨p, hp, rfl⟩) hlt]
    exact hPc p hp hlt

end Hunt

end NES
