import NES.Cartridge

/-!
# The PPU (`NesPpu.cpp`, `BaseNesPpu.cpp`, `DefaultNesPpu.h`)

One call of `Ppu.exec` is one PPU dot. Most of the PPU only reads the cartridge, so the
rendering code is written as pure functions `Cartridge → Ppu → Ppu`; the few places where
the PPU acts on the rest of the console (the NMI line, OAM DMA requests, the controller
poll on scanline 241) are in `M`.
-/

namespace NES.Ppu

-- Shifts take part in the same type unification as the other bit operators, so that
-- literals in mixed expressions get the type of the fields around them.
local macro_rules | `($x <<< $y) => `(binop% HShiftLeft.hShiftLeft $x $y)
local macro_rules | `($x >>> $y) => `(binop% HShiftRight.hShiftRight $x $y)

/-- NTSC: vertical blank starts on scanline 241 and scanline 260 is the last one. -/
def nmiScanline : Int32 := 241
def vblankEnd : Int32 := 260

/-- `_paletteRamMask`. -/
@[inline] def paletteRamMask (p : Ppu) : UInt8 := if p.mask.grayscale then 0x30 else 0x3F

/-- `_minimumDrawBgCycle`. -/
@[inline] def minimumDrawBgCycle (p : Ppu) : UInt32 :=
  if p.mask.backgroundEnabled then (if p.mask.backgroundMask then 0 else 8) else 300

/-- `_minimumDrawSpriteCycle` and `_minimumDrawSpriteStandardCycle` (equal without the
"force first column" option). -/
@[inline] def minimumDrawSpriteCycle (p : Ppu) : UInt32 :=
  if p.mask.spritesEnabled then (if p.mask.spriteMask then 0 else 8) else 300

/-- `SetOpenBus`: refresh the bits in `mask`, let the others decay after three frames. -/
def setOpenBus (mask value : UInt8) (p : Ppu) : Ppu :=
  if mask == 0xFF then
    { p with openBus := value, openBusDecayStamp := Array.replicate 8 p.frameCount }
  else Id.run do
    let mut openBus := p.openBus
    let mut stamps := p.openBusDecayStamp
    for i in [0:8] do
      let bit : UInt8 := 1 <<< i.toUInt8
      if mask &&& bit != 0 then
        openBus := (openBus &&& ~~~bit) ||| (value &&& bit)
        stamps := stamps.set! i p.frameCount
      else if p.frameCount - stamps[i]! > 3 then
        openBus := openBus &&& ~~~bit
    return { p with openBus := openBus, openBusDecayStamp := stamps }

/-- `ReadSpriteRam`, including the optional OAM decay. -/
def readSpriteRam (cpuCycle : UInt64) (addr : UInt8) (p : Ppu) : UInt8 × Ppu :=
  if !p.enableOamDecay then (p.spriteRam[addr.toNat]!, p)
  else
    let row := (addr >>> 3).toNat
    let elapsed := cpuCycle - p.oamDecayCycles[row]!
    let p :=
      if elapsed <= 3000 then
        { p with oamDecayCycles := p.oamDecayCycles.set! row cpuCycle }
      else Id.run do
        let mut ram := p.spriteRam
        for i in [0:8] do
          let sprAddr : UInt8 := (addr &&& 0xF8) ||| i.toUInt8
          ram := ram.set! sprAddr.toNat (if sprAddr &&& 0x03 == 0x02 then sprAddr &&& 0xE3 else sprAddr)
        return { p with spriteRam := ram }
    (p.spriteRam[addr.toNat]!, p)

/-- `WriteSpriteRam`. -/
def writeSpriteRam (cpuCycle : UInt64) (addr value : UInt8) (p : Ppu) : Ppu :=
  let p := { p with spriteRam := p.spriteRam.set! addr.toNat value }
  if p.enableOamDecay then
    { p with oamDecayCycles := p.oamDecayCycles.set! (addr >>> 3).toNat cpuCycle }
  else p

/-- `ReadPaletteRam`. -/
def readPaletteRam (p : Ppu) (addr : UInt16) : UInt8 :=
  let addr := addr &&& 0x1F
  let addr := if addr == 0x10 || addr == 0x14 || addr == 0x18 || addr == 0x1C then addr &&& 0x0F else addr
  p.paletteRam[addr.toNat]!

/-- `WritePaletteRam`. -/
def writePaletteRam (addr : UInt16) (value : UInt8) (p : Ppu) : Ppu :=
  let addr := (addr &&& 0x1F).toNat
  let value := value &&& 0x3F
  let ram := p.paletteRam
  let p := { p with paletteRam := ByteArray.empty }
  let ram :=
    if addr &&& 0x03 == 0 then (ram.set! (addr &&& 0x0F) value).set! (addr ||| 0x10) value
    else ram.set! addr value
  { p with paletteRam := ram }

/-- `IncVerticalScrolling`. -/
def incVerticalScrolling (p : Ppu) : Ppu :=
  let addr := p.videoRamAddr
  let addr : UInt16 :=
    if addr &&& 0x7000 != 0x7000 then addr + 0x1000
    else
      let addr := addr &&& 0x8FFF
      let y := (addr &&& 0x03E0) >>> 5
      let (y, addr) : UInt16 × UInt16 :=
        if y == 29 then (0, addr ^^^ 0x0800) else if y == 31 then (0, addr) else (y + 1, addr)
      (addr &&& 0xFC1F) ||| (y <<< 5)
  { p with videoRamAddr := addr }

/-- `IncHorizontalScrolling`. -/
def incHorizontalScrolling (p : Ppu) : Ppu :=
  let addr := p.videoRamAddr
  { p with videoRamAddr := if addr &&& 0x001F == 31 then (addr &&& 0xFFE0) ^^^ 0x0400 else addr + 1 }

@[inline] def nameTableAddr (p : Ppu) : UInt16 := 0x2000 ||| (p.videoRamAddr &&& 0x0FFF)

@[inline] def attributeAddr (p : Ppu) : UInt16 :=
  0x23C0 ||| (p.videoRamAddr &&& 0x0C00) ||| ((p.videoRamAddr >>> 4) &&& 0x38) |||
    ((p.videoRamAddr >>> 2) &&& 0x07)

/-- `SetBusAddress`. NROM does not watch the PPU address bus. -/
@[inline] def setBusAddress (addr : UInt16) (p : Ppu) : Ppu := { p with ppuBusAddress := addr }

/-- `UpdateVideoRamAddr`: the address increment after an access to $2007. -/
def updateVideoRamAddr (p : Ppu) : Ppu :=
  if p.scanline >= 240 || !p.renderingEnabled then
    let v := (p.videoRamAddr + (if p.control.verticalWrite then 32 else 1)) &&& 0x7FFF
    { p with videoRamAddr := v, ppuBusAddress := v &&& 0x3FFF }
  else incVerticalScrolling (incHorizontalScrolling p)

/-- `LoadTileInfo`: the four background fetches of each 8-dot group. -/
def loadTileInfo (cart : Cartridge) (p : Ppu) : Ppu :=
  if !p.renderingEnabled then p
  else
    let step := p.cycle &&& 0x07
    if step == 1 then
      let addr := nameTableAddr p
      let tileIndex := cart.readVram addr
      { p with
        previousTilePalette := p.currentTilePalette
        currentTilePalette := p.tile.paletteOffset
        lowBitShift := p.lowBitShift ||| p.tile.lowByte.toUInt16
        highBitShift := p.highBitShift ||| p.tile.highByte.toUInt16
        ppuBusAddress := addr
        tile := { p.tile with
          tileAddr := (tileIndex.toUInt16 <<< 4) ||| (p.videoRamAddr >>> 12) |||
            p.control.backgroundPatternAddr } }
    else if step == 3 then
      let shift := ((p.videoRamAddr >>> 4) &&& 0x04) ||| (p.videoRamAddr &&& 0x02)
      let addr := attributeAddr p
      let v := cart.readVram addr
      { p with
        ppuBusAddress := addr
        tile := { p.tile with paletteOffset := ((v >>> shift.toUInt8) &&& 0x03) <<< 2 } }
    else if step == 5 then
      let addr := p.tile.tileAddr
      { p with ppuBusAddress := addr, tile := { p.tile with lowByte := cart.readVram addr } }
    else if step == 7 then
      let addr := p.tile.tileAddr + 8
      { p with ppuBusAddress := addr, tile := { p.tile with highByte := cart.readVram addr } }
    else p

/-- The pattern table address of row `lineOffset` of sprite tile `tileIndex`. -/
def spriteTileAddr (p : Ppu) (tileIndex lineOffset : UInt8) : UInt16 :=
  if p.control.largeSprites then
    ((if tileIndex &&& 0x01 != 0 then 0x1000 else 0x0000) ||| ((tileIndex &&& 0xFE).toUInt16 <<< 4)) +
      (if lineOffset >= 8 then lineOffset.toUInt16 + 8 else lineOffset.toUInt16)
  else
    ((tileIndex.toUInt16 <<< 4) ||| p.control.spritePatternAddr) + lineOffset.toUInt16

/-- `LoadSpriteTileInfo` / `LoadSprite`: fetch the pattern bytes of the next sprite of
secondary OAM, for the following scanline. -/
def loadSpriteTileInfo (cart : Cartridge) (p : Ppu) : Ppu := Id.run do
  let base := p.spriteIndex.toNat * 4
  let spriteY := p.secondarySpriteRam[base]!
  let tileIndex := p.secondarySpriteRam[base + 1]!
  let attributes := p.secondarySpriteRam[base + 2]!
  let spriteX := p.secondarySpriteRam[base + 3]!
  let verticalMirror := attributes &&& 0x80 != 0
  let delta : Int := p.scanline.toInt - spriteY.toNat
  let line : Int := if verticalMirror then (if p.control.largeSprites then 15 else 7) - delta else delta
  let lineOffset : UInt8 := UInt8.ofNat (line % 256).toNat
  let tileAddr := spriteTileAddr p tileIndex lineOffset
  let mut p := p
  if p.spriteIndex < p.spriteCount.toUInt32 && spriteY < 240 then
    let info : SpriteInfo := {
      backgroundPriority := attributes &&& 0x20 != 0
      horizontalMirror := attributes &&& 0x40 != 0
      paletteOffset := ((attributes &&& 0x03) <<< 2) ||| 0x10
      lowByte := cart.readVram tileAddr
      highByte := cart.readVram (tileAddr + 8)
      spriteX := spriteX }
    p := { p with
      ppuBusAddress := tileAddr + 8
      spriteTiles := p.spriteTiles.set! p.spriteIndex.toNat info }
    if p.scanline >= 0 then
      -- sprites read on the pre-render scanline are not shown on scanline 0
      let mut hasSprite := p.hasSprite
      p := { p with hasSprite := ByteArray.empty }
      for i in [0:8] do
        if spriteX.toNat + i + 1 < 257 then
          hasSprite := hasSprite.set! (spriteX.toNat + i + 1) 1
      p := { p with hasSprite := hasSprite }
  else
    -- fetches of tile $FF for the unused slots
    p := { p with ppuBusAddress := spriteTileAddr p 0xFF 0 + 8 }
  return { p with spriteIndex := p.spriteIndex + 1 }

/-- `GetPixelColor`: the palette entry of the current dot, and whether it is a sprite 0
hit. -/
def getPixelColor (p : Ppu) : UInt8 × Bool := Id.run do
  let offset := p.xScroll
  let cycle := p.cycle
  let mut backgroundColor : UInt8 := 0
  if cycle > minimumDrawBgCycle p then
    backgroundColor :=
      ((((p.lowBitShift <<< offset.toUInt16) &&& 0x8000) >>> 15) |||
        (((p.highBitShift <<< offset.toUInt16) &&& 0x8000) >>> 14)).toUInt8
  let spriteBgColor := backgroundColor
  let mut hit := false
  if p.hasSprite[cycle.toNat]! != 0 && cycle > minimumDrawSpriteCycle p then
    for i in [0:p.spriteCount.toNat] do
      let sprite := p.spriteTiles[i]!
      let shift : Int := cycle.toNat - sprite.spriteX.toNat - 1
      if shift >= 0 && shift < 8 then
        let sh := UInt8.ofNat shift.toNat
        let spriteColor : UInt8 :=
          if sprite.horizontalMirror then
            ((sprite.lowByte >>> sh) &&& 0x01) ||| (((sprite.highByte >>> sh) &&& 0x01) <<< 1)
          else
            (((sprite.lowByte <<< sh) &&& 0x80) >>> 7) ||| (((sprite.highByte <<< sh) &&& 0x80) >>> 6)
        if spriteColor != 0 then
          -- the first sprite with a visible pixel wins
          if i == 0 && spriteBgColor != 0 && p.sprite0Visible && cycle != 256 &&
              p.mask.backgroundEnabled && !p.statusFlags.sprite0Hit &&
              cycle > minimumDrawSpriteCycle p then
            hit := true
          if backgroundColor == 0 || !sprite.backgroundPriority then
            return (sprite.paletteOffset + spriteColor, hit)
          break
  let palette :=
    if offset.toUInt32 + ((cycle - 1) &&& 0x07) < 8 then p.previousTilePalette else p.currentTilePalette
  return (palette + backgroundColor, hit)

/-- `DefaultNesPpu::DrawPixel`. -/
def drawPixel (p : Ppu) : Ppu :=
  let index := (p.scanline.toInt.toNat <<< 8) + p.cycle.toNat - 1
  if p.renderingEnabled || (p.videoRamAddr &&& 0x3F00) != 0x3F00 then
    let (color, hit) := getPixelColor p
    let value := p.paletteRam[(if color &&& 0x03 != 0 then color else 0).toNat]!
    let p := if hit then { p with statusFlags := { p.statusFlags with sprite0Hit := true } } else p
    { p with outputBuffer := p.outputBuffer.set! index value }
  else
    -- forced blanking with v inside the palette: that palette entry is shown
    let value := p.paletteRam[(p.videoRamAddr &&& 0x1F).toNat]!
    { p with outputBuffer := p.outputBuffer.set! index value }

/-- Is the Y coordinate in the OAM copy buffer on the current scanline? -/
@[inline] def copyBufferInRange (p : Ppu) : Bool :=
  let sl := p.scanline.toInt
  let y : Int := p.oamCopybuffer.toNat
  sl >= y && sl < y + (if p.control.largeSprites then 16 else 8)

/-- `ProcessSpriteEvaluationStart`. -/
def processSpriteEvaluationStart (p : Ppu) : Ppu :=
  { p with
    sprite0Added := false
    spriteInRange := false
    secondaryOamAddr := 0
    overflowBugCounter := 0
    oamCopyDone := false
    spriteAddrH := (p.spriteRamAddr >>> 2) &&& 0x3F
    spriteAddrL := p.spriteRamAddr &&& 0x03 }

/-- `ProcessSpriteEvaluationEnd`. -/
def processSpriteEvaluationEnd (cfg : Config) (p : Ppu) : Ppu :=
  let count := (p.secondaryOamAddr + 3) >>> 2
  let count := if cfg.enablePpuSpriteEvalBug && copyBufferInRange p && count < 8 then count + 1 else count
  { p with sprite0Visible := p.sprite0Added, spriteCount := count }

/-- `ProcessSpriteEvaluation`: clear secondary OAM on dots 1-64, then copy the sprites of
the next scanline into it, with the hardware's overflow bug. -/
def processSpriteEvaluation (cfg : Config) (cpuCycle : UInt64) (p : Ppu) : Ppu :=
  if !p.renderingEnabled then p
  else if p.cycle < 65 then
    { p with
      oamCopybuffer := 0xFF
      secondarySpriteRam := p.secondarySpriteRam.set! ((p.cycle - 1) >>> 1).toNat 0xFF }
  else if p.cycle &&& 0x01 != 0 then
    let p := if p.cycle == 65 then processSpriteEvaluationStart p else p
    let (v, p) := readSpriteRam cpuCycle p.spriteRamAddr p
    { p with oamCopybuffer := v }
  else Id.run do
    let mut p := if p.cycle == 256 then processSpriteEvaluationEnd cfg p else p
    if p.oamCopyDone && !cfg.enablePpuSpriteEvalBug then
      p := { p with spriteAddrH := (p.spriteAddrH + 1) &&& 0x3F }
      if p.secondaryOamAddr >= 0x20 then
        p := { p with oamCopybuffer := p.secondarySpriteRam[(p.secondaryOamAddr &&& 0x1F).toNat]! }
    else
      if !p.spriteInRange && copyBufferInRange p then
        p := { p with spriteInRange := !p.oamCopyDone }
      if p.secondaryOamAddr < 0x20 then
        -- copy one byte to secondary OAM
        p := { p with secondarySpriteRam := p.secondarySpriteRam.set! p.secondaryOamAddr.toNat p.oamCopybuffer }
        if p.spriteInRange then
          if p.cycle == 66 then
            p := { p with sprite0Added := true }
          p := { p with spriteAddrL := p.spriteAddrL + 1, secondaryOamAddr := p.secondaryOamAddr + 1 }
          if p.spriteAddrL >= 4 then
            p := { p with spriteAddrH := (p.spriteAddrH + 1) &&& 0x3F, spriteAddrL := 0 }
            if p.spriteAddrH == 0 then
              p := { p with oamCopyDone := true }
          if p.secondaryOamAddr &&& 0x03 == 0 then
            -- all four bytes copied
            p := { p with spriteInRange := false }
            if p.spriteAddrL != 0 then
              if !copyBufferInRange p then
                p := { p with spriteAddrL := 0 }
        else
          -- nothing to copy, skip to the next sprite
          p := { p with spriteAddrH := (p.spriteAddrH + 1) &&& 0x3F, spriteAddrL := 0 }
          if p.spriteAddrH == 0 then
            p := { p with oamCopyDone := true }
      else
        -- secondary OAM is full: writes to it turn into reads
        p := { p with oamCopybuffer := p.secondarySpriteRam[(p.secondaryOamAddr &&& 0x1F).toNat]! }
        if p.oamCopyDone then
          p := { p with spriteAddrH := (p.spriteAddrH + 1) &&& 0x3F, spriteAddrL := 0 }
        else if p.spriteInRange then
          -- a ninth sprite: overflow
          p := { p with
            statusFlags := { p.statusFlags with spriteOverflow := true }
            spriteAddrL := p.spriteAddrL + 1 }
          if p.spriteAddrL == 4 then
            p := { p with spriteAddrH := (p.spriteAddrH + 1) &&& 0x3F, spriteAddrL := 0 }
          if p.overflowBugCounter == 0 then
            p := { p with overflowBugCounter := 3 }
          else
            p := { p with overflowBugCounter := p.overflowBugCounter - 1 }
            if p.overflowBugCounter == 0 then
              p := { p with oamCopyDone := true, spriteAddrL := 0 }
        else
          -- not on this scanline: the hardware bug increments both H and L
          p := { p with
            spriteAddrH := (p.spriteAddrH + 1) &&& 0x3F
            spriteAddrL := (p.spriteAddrL + 1) &&& 0x03 }
          if p.spriteAddrH == 0 then
            p := { p with oamCopyDone := true }
    return { p with spriteRamAddr := (p.spriteAddrL &&& 0x03) ||| (p.spriteAddrH <<< 2) }

/-- `ProcessScanlineImpl`: dots 1-340 of the pre-render line and the visible lines.
`p.cycle` is already the dot being processed. -/
def processScanline (cfg : Config) (cpuCycle : UInt64) (cart : Cartridge) (p : Ppu) : Ppu :=
  let cycle := p.cycle
  if cycle <= 256 then
    let p := loadTileInfo cart p
    let p :=
      if p.prevRenderingEnabled && cycle &&& 0x07 == 0 then
        let p := incHorizontalScrolling p
        if cycle == 256 then incVerticalScrolling p else p
      else p
    if p.scanline >= 0 then
      let p := drawPixel p
      let p := { p with lowBitShift := p.lowBitShift <<< 1, highBitShift := p.highBitShift <<< 1 }
      processSpriteEvaluation cfg cpuCycle p
    else if cycle < 9 then
      -- pre-render scanline
      let p := if cycle == 1 then { p with statusFlags := { p.statusFlags with verticalBlank := false } } else p
      if p.spriteRamAddr >= 0x08 && p.renderingEnabled && !cfg.disableOamAddrBug then
        -- OAMADDR >= 8 when rendering starts: its row is copied over the first 8 bytes of OAM
        let (v, p) := readSpriteRam cpuCycle ((p.spriteRamAddr &&& 0xF8) + (cycle - 1).toUInt8) p
        writeSpriteRam cpuCycle (cycle - 1).toUInt8 v p
      else p
    else p
  else if cycle <= 320 then
    let p :=
      if cycle == 257 then
        let p := { p with spriteIndex := 0, hasSprite := zeroBytes 257 }
        if p.prevRenderingEnabled then
          -- copy the horizontal scroll from t
          { p with videoRamAddr := (p.videoRamAddr &&& 0xFBE0) ||| (p.tmpVideoRamAddr &&& 0x041F) }
        else p
      else p
    if p.renderingEnabled then
      -- OAMADDR is held at 0 during the sprite fetches
      let p := { p with spriteRamAddr := 0 }
      let step := (cycle - 257) % 8
      let p :=
        if step == 0 then setBusAddress (nameTableAddr p) p        -- garbage nametable fetch
        else if step == 2 then setBusAddress (attributeAddr p) p   -- garbage attribute fetch
        else if step == 4 then loadSpriteTileInfo cart p
        else p
      if p.scanline == -1 && cycle >= 280 && cycle <= 304 then
        -- copy the vertical scroll from t
        { p with videoRamAddr := (p.videoRamAddr &&& 0x841F) ||| (p.tmpVideoRamAddr &&& 0x7BE0) }
      else p
    else p
  else if cycle <= 336 then
    let p := loadTileInfo cart p
    if cycle == 321 then
      if p.renderingEnabled then { p with oamCopybuffer := p.secondarySpriteRam[0]! } else p
    else if p.prevRenderingEnabled && (cycle == 328 || cycle == 336) then
      incHorizontalScrolling { p with lowBitShift := p.lowBitShift <<< 8, highBitShift := p.highBitShift <<< 8 }
    else p
  else if cycle == 337 || cycle == 339 then
    if p.renderingEnabled then
      let addr := nameTableAddr p
      let p := { p with ppuBusAddress := addr, tile := { p.tile with tileAddr := (cart.readVram addr).toUInt16 } }
      if p.scanline == -1 && cycle == 339 && p.frameCount &&& 0x01 != 0 then
        -- with rendering on, every odd frame is one dot shorter
        { p with cycle := 340 }
      else p
    else p
  else p

/-- `SetOamCorruptionFlags`. -/
def setOamCorruptionFlags (cfg : Config) (p : Ppu) : Ppu :=
  if !cfg.enablePpuOamRowCorruption then p
  else if p.cycle < 64 then
    { p with corruptOamRow := p.corruptOamRow ||| ((1 : UInt32) <<< (p.cycle >>> 1)) }
  else if p.cycle >= 256 && p.cycle < 320 then
    let base := (p.cycle - 256) >>> 3
    let offset := min 3 ((p.cycle - 256) &&& 0x07)
    { p with corruptOamRow := p.corruptOamRow ||| ((1 : UInt32) <<< (base * 4 + offset)) }
  else p

/-- `ProcessOamCorruption`: copy the first OAM row over every flagged row. -/
def processOamCorruption (cfg : Config) (p : Ppu) : Ppu :=
  if !cfg.enablePpuOamRowCorruption then p
  else Id.run do
    let mut ram := p.spriteRam
    for i in [1:32] do
      if p.corruptOamRow &&& ((1 : UInt32) <<< i.toUInt32) != 0 then
        for j in [0:8] do
          ram := ram.set! (i * 8 + j) ram[j]!
    return { p with spriteRam := ram, corruptOamRow := 0 }

/-- `UpdateState`: the delayed effects of register writes. Runs after a dot whenever
`needStateUpdate` is set. -/
def updateState (cfg : Config) (p : Ppu) : Ppu := Id.run do
  let mut p := { p with needStateUpdate := false }
  -- the rendering flag takes effect one dot late
  if p.prevRenderingEnabled != p.renderingEnabled then
    p := { p with prevRenderingEnabled := p.renderingEnabled }
    if p.scanline < 240 then
      if p.prevRenderingEnabled then
        p := processOamCorruption cfg p
      else
        p := setOamCorruptionFlags cfg p
        -- rendering was turned off mid-screen: the bus goes back to v
        p := setBusAddress (p.videoRamAddr &&& 0x3FFF) p
        if p.cycle >= 65 && p.cycle <= 256 then
          -- turning rendering off during sprite evaluation bumps OAMADDR
          let addr := p.spriteRamAddr + 1
          p := { p with spriteRamAddr := addr, spriteAddrH := (addr >>> 2) &&& 0x3F, spriteAddrL := addr &&& 0x03 }
  let enabled := p.mask.backgroundEnabled || p.mask.spritesEnabled
  if p.renderingEnabled != enabled then
    p := { p with renderingEnabled := enabled, needStateUpdate := true }
  if p.updateVramAddrDelay > 0 then
    p := { p with updateVramAddrDelay := p.updateVramAddrDelay - 1 }
    if p.updateVramAddrDelay == 0 then
      if cfg.enablePpu2006ScrollGlitch && p.scanline < 240 && p.renderingEnabled then
        -- a $2006 update landing on a scroll increment is ANDed with the incremented value
        if p.cycle == 257 then
          p := { p with videoRamAddr := p.videoRamAddr &&& p.updateVramAddr }
        else if p.cycle > 0 && p.cycle &&& 0x07 == 0 && (p.cycle <= 256 || p.cycle > 320) then
          p := { p with videoRamAddr :=
            (p.updateVramAddr &&& 0xFBE0) ||| (p.videoRamAddr &&& p.updateVramAddr &&& 0x041F) }
        else
          p := { p with videoRamAddr := p.updateVramAddr }
      else
        p := { p with videoRamAddr := p.updateVramAddr }
      p := { p with tmpVideoRamAddr := p.videoRamAddr }
      if p.scanline >= 240 || !p.renderingEnabled then
        p := setBusAddress (p.videoRamAddr &&& 0x3FFF) p
    else
      p := { p with needStateUpdate := true }
  if p.ignoreVramRead > 0 then
    p := { p with ignoreVramRead := p.ignoreVramRead - 1 }
    if p.ignoreVramRead > 0 then
      p := { p with needStateUpdate := true }
  if p.needVideoRamIncrement then
    -- the increment after a $2007 access is one dot late
    p := updateVideoRamAddr { p with needVideoRamIncrement := false }
  return p

/-- `BaseControlManager::UpdateInputState`: sample what the person is holding. Both pads
see it the next time the game strobes them. -/
def updateInputState : M Unit :=
  modCtl fun c => { c with
    pad1 := { c.pad1 with pressed := MByte.ofMask c.next.pad1 c.next.unk1 }
    pad2 := { c.pad2 with pressed := MByte.ofMask c.next.pad2 c.next.unk2 }
    resetPressed := c.next.reset
    powerPressed := c.next.power
    pollCounter := c.pollCounter + 1 }

/-- `ProcessScanlineFirstCycle`: dot 0 of each scanline. -/
def processScanlineFirstCycle : M Unit := do
  let cfg ← getCfg
  modPpu fun p =>
    let p := { p with cycle := 0, scanline := p.scanline + 1 }
    if p.scanline > vblankEnd then
      let p := { p with scanline := -1, spriteCount := 0 }
      if p.renderingEnabled then processOamCorruption cfg p else p
    else p
  let scanline := (← getPpu).scanline
  if scanline == 241 then
    updateInputState
  if scanline < 240 then
    modPpu fun p =>
      if p.scanline == -1 then
        { p with
          statusFlags := { p.statusFlags with spriteOverflow := false, sprite0Hit := false }
          allowFullPpuAccess := true }
      else if p.prevRenderingEnabled && (p.scanline > 0 || p.frameCount &&& 0x01 == 0) then
        -- the bus shows the tile address worked out by the fetches at the end of the last line
        setBusAddress ((p.tile.tileAddr <<< 4) ||| (p.videoRamAddr >>> 12) ||| p.control.backgroundPatternAddr) p
      else p
  else if scanline == 240 then
    -- end of the picture: `SendFrame`
    modPpu fun p =>
      { setBusAddress (p.videoRamAddr &&& 0x3FFF) p with
        enableOamDecay := cfg.enableOamDecay
        frameCount := p.frameCount + 1 }
    -- `BaseControlManager::ProcessEndOfFrame`
    modCtl fun c =>
      { c with lagCounter := if c.wasInputRead then c.lagCounter else c.lagCounter + 1, wasInputRead := false }

/-- `NesPpu::Exec`: one PPU dot. -/
def exec : M Unit := do
  let (cycle, scanline) := (fun (p : Ppu) => (p.cycle, p.scanline)) (← getPpu)
  if cycle < 340 then
    if scanline < 240 then
      modify fun s =>
        { s with ppu := processScanline s.cfg s.cpu.cycleCount s.cart { s.ppu with cycle := cycle + 1 } }
      if scanline == -1 && cycle == 0 then
        -- dot 1 of the pre-render line ends vertical blank
        Cpu.clearNmiFlag
    else
      modPpu fun p => { p with cycle := cycle + 1 }
      if cycle == 0 && scanline == nmiScanline then
        let (prevent, nmi) := (fun (p : Ppu) => (p.preventVblFlag, p.control.nmiOnVerticalBlank)) (← getPpu)
        if !prevent then
          modPpu fun p => { p with statusFlags := { p.statusFlags with verticalBlank := true } }
          if nmi then Cpu.setNmiFlag
        modPpu fun p => { p with preventVblFlag := false }
  else
    processScanlineFirstCycle
  if (← getPpu).needStateUpdate then
    let cfg ← getCfg
    modPpu (updateState cfg)

/-- `NesPpu::Run`: catch the PPU up with the CPU's master clock. As in Mesen, at least one
dot always runs. -/
def run (runTo : UInt64) : M Unit := do
  let clock := (← getPpu).masterClock
  let dots := max 1 ((runTo.toNat - clock.toNat) / 4)
  repeatM dots do
    exec
    modPpu fun p => { p with masterClock := p.masterClock + 4 }

/-- `UpdateStatusFlag`: the side effects of reading $2002. -/
def updateStatusFlag : M Unit := do
  modPpu fun p =>
    { p with
      statusFlags := { p.statusFlags with verticalBlank := false }
      -- reading one dot before the flag is set suppresses it, and the NMI, for this frame
      preventVblFlag := p.preventVblFlag || (p.scanline == nmiScanline && p.cycle == 0) }
  Cpu.clearNmiFlag

/-- `NesPpu::ReadRam`: a CPU read of $2000-$3FFF. -/
def readRam (addr : UInt16) : M UInt8 := do
  let cfg ← getCfg
  let reg := addr &&& 0x07
  let mut openBusMask : UInt8 := 0xFF
  let mut returnValue : UInt8 := 0
  if reg == 2 then
    let st := (← getPpu).statusFlags
    returnValue := (b2u8 st.spriteOverflow <<< 5) ||| (b2u8 st.sprite0Hit <<< 6) ||| (b2u8 st.verticalBlank <<< 7)
    modPpu fun p => { p with writeToggle := false }
    updateStatusFlag
    openBusMask := 0x1F
  else if reg == 4 then
    if !cfg.disablePpu2004Reads then
      let (scanline, rendering, cycle) :=
        (fun (p : Ppu) => (p.scanline, p.renderingEnabled, p.cycle)) (← getPpu)
      if scanline <= 239 && rendering then
        if cycle >= 257 && cycle <= 320 then
          let step := if (cycle - 257) % 8 > 3 then 3 else (cycle - 257) % 8
          let oamAddr := ((cycle - 257) / 8 * 4 + step).toUInt8
          modPpu fun p => { p with secondaryOamAddr := oamAddr, oamCopybuffer := p.secondarySpriteRam[oamAddr.toNat]! }
        returnValue := (← getPpu).oamCopybuffer
      else
        let cc := (← getCpu).cycleCount
        let addr := (← getPpu).spriteRamAddr
        returnValue ← modifyGet fun s =>
          let (v, p) := readSpriteRam cc addr s.ppu
          (v, { s with ppu := p })
      openBusMask := 0x00
  else if reg == 7 then
    let (allow, ignore) := (fun (p : Ppu) => (p.allowFullPpuAccess, p.ignoreVramRead)) (← getPpu)
    if !allow && cfg.restrictPpuAccessOnFirstFrame then
      openBusMask := 0x00
      returnValue := 0
    else if ignore != 0 then
      -- two reads of $2007 on consecutive CPU cycles: the second one is ignored
      openBusMask := 0xFF
    else
      let busAddr := (← getPpu).ppuBusAddress &&& 0x3FFF
      returnValue := (← getPpu).memoryReadBuffer
      modify fun s => { s with ppu := { s.ppu with ppuBusAddress := busAddr, memoryReadBuffer := s.cart.readVram busAddr } }
      if busAddr >= 0x3F00 && !cfg.disablePaletteRead then
        returnValue := (fun (p : Ppu) => (readPaletteRam p busAddr &&& paletteRamMask p) ||| (p.openBus &&& 0xC0)) (← getPpu)
        openBusMask := 0xC0
      else
        openBusMask := 0x00
      modPpu fun p => { p with ignoreVramRead := 6, needStateUpdate := true, needVideoRamIncrement := true }
  -- `ApplyOpenBus`
  let mask := openBusMask
  let value := returnValue
  modPpu (setOpenBus (~~~mask) value)
  return value ||| ((← getPpu).openBus &&& mask)

/-- `ProcessTmpAddrScrollGlitch`. -/
def processTmpAddrScrollGlitch (cfg : Config) (normalAddr value mask : UInt16) (p : Ppu) : Ppu :=
  let p := { p with tmpVideoRamAddr := normalAddr }
  if p.cycle == 257 && cfg.enablePpu2000ScrollGlitch && p.scanline < 240 && p.renderingEnabled then
    -- a write on dot 257 puts open bus bits into v
    { p with videoRamAddr := (p.videoRamAddr &&& ~~~mask) ||| (value &&& mask) }
  else p

/-- `SetControlRegister`: a write to $2000. -/
def setControlRegister (value : UInt8) : M Unit := do
  let cfg ← getCfg
  if !(← getPpu).allowFullPpuAccess && cfg.restrictPpuAccessOnFirstFrame then
    return
  let openBus ← getOpenBus
  modPpu fun p =>
    let normalAddr := (p.tmpVideoRamAddr &&& 0xF3FF) ||| ((value &&& 0x03).toUInt16 <<< 10)
    let p := processTmpAddrScrollGlitch cfg normalAddr (openBus.toUInt16 <<< 10) 0x0400 p
    { p with control := {
        verticalWrite := value &&& 0x04 != 0
        spritePatternAddr := if value &&& 0x08 != 0 then 0x1000 else 0x0000
        backgroundPatternAddr := if value &&& 0x10 != 0 then 0x1000 else 0x0000
        largeSprites := value &&& 0x20 != 0
        secondaryPpu := value &&& 0x40 != 0
        nmiOnVerticalBlank := value &&& 0x80 != 0 } }
  -- toggling the NMI enable during vertical blank can raise the NMI line again
  if value &&& 0x80 == 0 then
    Cpu.clearNmiFlag
  else if (← getPpu).statusFlags.verticalBlank then
    Cpu.setNmiFlag

/-- `SetMaskRegister`: a write to $2001. -/
def setMaskRegister (value : UInt8) : M Unit := do
  let cfg ← getCfg
  if !(← getPpu).allowFullPpuAccess && cfg.restrictPpuAccessOnFirstFrame then
    return
  modPpu fun p =>
    let mask : PpuMaskFlags := {
      grayscale := value &&& 0x01 != 0
      backgroundMask := value &&& 0x02 != 0
      spriteMask := value &&& 0x04 != 0
      backgroundEnabled := value &&& 0x08 != 0
      spritesEnabled := value &&& 0x10 != 0
      intensifyRed := value &&& 0x20 != 0
      intensifyGreen := value &&& 0x40 != 0
      intensifyBlue := value &&& 0x80 != 0 }
    { p with
      mask := mask
      needStateUpdate := p.needStateUpdate || p.renderingEnabled != (mask.backgroundEnabled || mask.spritesEnabled) }

/-- `NesPpu::WriteRam`: a CPU write to $2000-$3FFF or $4014. -/
def writeRam (addr : UInt16) (value : UInt8) : M Unit := do
  if addr == 0x4014 then
    Cpu.runDMATransfer value
    return
  let cfg ← getCfg
  modPpu (setOpenBus 0xFF value)
  let reg := addr &&& 0x07
  if reg == 0 then setControlRegister value
  else if reg == 1 then setMaskRegister value
  else if reg == 3 then modPpu fun p => { p with spriteRamAddr := value }
  else if reg == 4 then
    let cc := (← getCpu).cycleCount
    modPpu fun p =>
      if p.scanline >= 240 || !p.renderingEnabled then
        -- the three unimplemented bits of the attribute byte read back as 0
        let value := if p.spriteRamAddr &&& 0x03 == 0x02 then value &&& 0xE3 else value
        let p := writeSpriteRam cc p.spriteRamAddr value p
        { p with spriteRamAddr := p.spriteRamAddr + 1 }
      else
        -- writes during rendering only bump the high 6 bits of OAMADDR
        { p with spriteRamAddr := p.spriteRamAddr + 4 }
  else if reg == 5 then
    if !(← getPpu).allowFullPpuAccess && cfg.restrictPpuAccessOnFirstFrame then
      return
    let openBus ← getOpenBus
    modPpu fun p =>
      let p :=
        if p.writeToggle then
          { p with tmpVideoRamAddr :=
              (p.tmpVideoRamAddr &&& 0x8C1F) ||| ((value &&& 0xF8).toUInt16 <<< 2) |||
                ((value &&& 0x07).toUInt16 <<< 12) }
        else
          let newAddr := (p.tmpVideoRamAddr &&& 0xFFE0) ||| (value >>> 3).toUInt16
          processTmpAddrScrollGlitch cfg newAddr (openBus >>> 3).toUInt16 0x001F { p with xScroll := value &&& 0x07 }
      { p with writeToggle := !p.writeToggle }
  else if reg == 6 then
    if !(← getPpu).allowFullPpuAccess && cfg.restrictPpuAccessOnFirstFrame then
      return
    let openBus ← getOpenBus
    modPpu fun p =>
      let p :=
        if p.writeToggle then
          let t := (p.tmpVideoRamAddr &&& 0xFF00) ||| value.toUInt16
          -- v is updated three dots later
          { p with tmpVideoRamAddr := t, needStateUpdate := true, updateVramAddrDelay := 3, updateVramAddr := t }
        else
          let newAddr := (p.tmpVideoRamAddr &&& 0x00FF) ||| ((value &&& 0x3F).toUInt16 <<< 8)
          processTmpAddrScrollGlitch cfg newAddr (openBus.toUInt16 <<< 8) 0x0C00 p
      { p with writeToggle := !p.writeToggle }
  else if reg == 7 then
    let (busAddr, blanking) :=
      (fun (p : Ppu) => (p.ppuBusAddress, p.scanline >= 240 || !p.renderingEnabled)) (← getPpu)
    if busAddr &&& 0x3FFF >= 0x3F00 then
      modPpu (writePaletteRam busAddr value)
    else if blanking then
      modCart fun c => c.writeVram (busAddr &&& 0x3FFF) value
    else
      -- during rendering the low byte of the address is written instead of the value
      modCart fun c => c.writeVram (busAddr &&& 0x3FFF) busAddr.toUInt8
    modPpu fun p => { p with needStateUpdate := true, needVideoRamIncrement := true }

/-- `NesPpu::Reset`. A power-on is `reset false` on the state built by `powerOn`. -/
def reset (softReset : Bool) : M Unit := do
  let cfg ← getCfg
  modPpu fun p =>
    let p := { p with masterClock := 0, oamDecayCycles := Array.replicate 0x40 0, enableOamDecay := cfg.enableOamDecay }
    if softReset && cfg.disablePpuReset then p
    else
      { p with
        preventVblFlag := false
        needStateUpdate := false
        prevRenderingEnabled := false
        renderingEnabled := false
        ignoreVramRead := 0
        openBus := 0
        openBusDecayStamp := Array.replicate 8 0
        tmpVideoRamAddr := 0
        highBitShift := 0
        lowBitShift := 0
        spriteRamAddr := 0
        xScroll := 0
        writeToggle := false
        control := {}
        mask := {}
        -- the vertical blank flag is unchanged by reset
        statusFlags := if softReset then p.statusFlags else { verticalBlank := p.statusFlags.verticalBlank }
        tile := {}
        currentTilePalette := 0
        previousTilePalette := 0
        ppuBusAddress := 0
        oamCopybuffer := 0
        spriteInRange := false
        sprite0Added := false
        spriteAddrH := 0
        spriteAddrL := 0
        oamCopyDone := false
        hasSprite := zeroBytes 257
        spriteTiles := Array.replicate 8 {}
        spriteCount := 0
        secondaryOamAddr := 0
        sprite0Visible := false
        spriteIndex := 0
        -- the first dot executed will be dot 0 of scanline 0
        scanline := -1
        cycle := 340
        frameCount := 1
        memoryReadBuffer := 0
        overflowBugCounter := 0
        updateVramAddrDelay := 0
        updateVramAddr := 0
        allowFullPpuAccess := false }

/-- The PPU as Mesen's constructor leaves it, before `reset false`. -/
def powerOn (pw : PowerOn) : Ppu :=
  { paletteRam := pw.paletteRam
    spriteRam := pw.spriteRam
    secondarySpriteRam := pw.secondarySpriteRam
    statusFlags := { verticalBlank := pw.verticalBlank } }

end NES.Ppu
