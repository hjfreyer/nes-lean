import NES.Spec.Console

/-! # First facts about the model

Unfolding lemmas for definitions of the console model, kept here so that `NES/Spec/`
holds definitions only. -/

namespace NES

theorem liftHw_apply {α} (f : M α) (s : Console) :
    liftHw f s = ((f s.hw).1, { s with hw := (f s.hw).2 }) := by
  cases s; rfl

namespace Console

theorem play_nil (s : Console) : s.play [] = s := rfl
theorem play_cons (s : Console) (b : UInt8) (r : List UInt8) :
    s.play (b :: r) = (runFrame { pad1 := b } s).play r := rfl

end Console

end NES
