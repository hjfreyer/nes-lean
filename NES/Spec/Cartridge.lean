module

public import NES.Spec.State

@[expose] public section

/-!
# The cartridge (`BaseMapper`, `NROM`)

Only mapper 0 is ported: 16 or 32 KB of PRG ROM at $8000-$FFFF, 8 KB of CHR ROM or RAM,
two nametables, and optionally 8 KB of RAM at $6000-$7FFF. NROM has no registers, so
writes to $8000-$FFFF do nothing.
-/

namespace NES.Cartridge

/-- Build an NROM cartridge from an iNES file. `none` if the file is not an iNES image of
mapper 0. `pw` supplies the power-on contents of the board's RAM; leave `pw.workRam` empty
for a board with nothing at $6000, which is what Mesen's game database says of Super
Mario Bros. -/
def ofINes (file : ByteArray) (pw : PowerOn := {}) : Option Cartridge :=
  if file.size < 16 then none
  else if file[0]! != 0x4E || file[1]! != 0x45 || file[2]! != 0x53 || file[3]! != 0x1A then none
  else
    let prgSize := file[4]!.toNat * 0x4000
    let chrSize := file[5]!.toNat * 0x2000
    let flags6 := file[6]!
    let mapper := (flags6 >>> 4) ||| (file[7]! &&& 0xF0)
    let trainer := if flags6 &&& 0x04 != 0 then 512 else 0
    let start := 16 + trainer
    if mapper != 0 || prgSize == 0 || file.size < start + prgSize + chrSize then none
    else
      let fourScreens := flags6 &&& 0x08 != 0
      some {
        prgRom := file.extract start (start + prgSize)
        chrRom := file.extract (start + prgSize) (start + prgSize + chrSize)
        chrRam := if chrSize == 0 then pw.chrRam else ByteArray.empty
        workRam := pw.workRam
        nametableRam := if fourScreens then pw.nametableRam ++ pw.nametableRam else pw.nametableRam
        mirroring :=
          if fourScreens then .fourScreens
          else if flags6 &&& 0x01 != 0 then .vertical else .horizontal }

/-- `BaseMapper::ReadRam` for $4020-$FFFF. Unmapped addresses read back the open bus. -/
def readRam (c : Cartridge) (addr : UInt16) (openBus : UInt8) : UInt8 :=
  if addr >= 0x8000 then
    c.prgRom[(addr.toNat - 0x8000) % c.prgRom.size]!
  else if addr >= 0x6000 && c.workRam.size > 0 then
    c.workRam[(addr.toNat - 0x6000) % c.workRam.size]!
  else openBus

/-- `BaseMapper::WriteRam` for $4020-$FFFF. -/
def writeRam (c : Cartridge) (addr : UInt16) (value : UInt8) : Cartridge :=
  if addr >= 0x6000 && addr < 0x8000 && c.workRam.size > 0 then
    { c with workRam := c.workRam.set! ((addr.toNat - 0x6000) % c.workRam.size) value }
  else c

/-- Which of the cartridge's nametables answers at PPU address `addr` ($2000-$3FFF). -/
def nametableIndex (c : Cartridge) (addr : UInt16) : Nat :=
  let slot := (addr.toNat >>> 10) &&& 3
  match c.mirroring with
  | .vertical => slot &&& 1
  | .horizontal => slot >>> 1
  | .fourScreens => slot
  | .screenAOnly => 0
  | .screenBOnly => 1

/-- `BaseMapper::InternalReadVram`. -/
def readVram (c : Cartridge) (addr : UInt16) : UInt8 :=
  if addr < 0x2000 then
    if c.chrRom.size > 0 then c.chrRom[addr.toNat % c.chrRom.size]!
    else if c.chrRam.size > 0 then c.chrRam[addr.toNat % c.chrRam.size]!
    else addr.toUInt8
  else if addr < 0x4000 then
    c.nametableRam[c.nametableIndex addr * 0x400 + (addr.toNat &&& 0x3FF)]!
  else addr.toUInt8

/-- `BaseMapper::InternalWriteVram`. CHR ROM ignores writes. -/
def writeVram (c : Cartridge) (addr : UInt16) (value : UInt8) : Cartridge :=
  if addr < 0x2000 then
    if c.chrRom.size == 0 && c.chrRam.size > 0 then
      { c with chrRam := c.chrRam.set! (addr.toNat % c.chrRam.size) value }
    else c
  else if addr < 0x4000 then
    { c with nametableRam :=
        c.nametableRam.set! (c.nametableIndex addr * 0x400 + (addr.toNat &&& 0x3FF)) value }
  else c

end NES.Cartridge
