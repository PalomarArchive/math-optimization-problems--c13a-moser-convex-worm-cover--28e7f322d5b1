module

public import MoserWormCover.WormDefs
public import MoserWormCover.SoundnessAndMain


@[expose] public section

theorem solution : MoserWorm.TargetStatement :=
  ⟨MoserWorm.UpperBound.optimalArea_upper_bound_wr,
   MoserWorm.UpperBound.areaExact_lt⟩
