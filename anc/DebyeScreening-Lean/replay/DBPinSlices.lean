import DBPinFill
import DBChi
import DBSlices

/-! FK decay from the subsequential weak-mass input. The radius in
the warm estimate needs only run through a cofinal subsequence of
multiples of any prescribed integer. -/
noncomputable section
namespace Debye.Cross
open Grid

variable {d z bK : ℝ}

theorem pin_decay_slices (hd : 0<d) (hd1 : d<1) (hz : 0<z) (hw : Slices d z bK) :
    ∃ ρ : ℝ, 0<ρ ∧ ConnectionDecay d z bK ρ := by
  obtain ⟨C,hC,h⟩ := sloss hd hd1 hz bK
  obtain ⟨t,K,L,E,ht,hk,hl,he,hwall⟩ := Cordon.wall_limit h hC.le hd hd1 hz
  obtain ⟨U,hu⟩ := strip_cost h hC.le hd hd1 hz
  have hp := (period_cost h hC.le hd hd1 hz).compare
  exact hwall.decay_slices hd (h.neutral.to_whole.to_dir hd hz.le) h.neutral hC.le
    (h.angle hd) hw hp (Room.price_pos _ hd) hu.compare (Real.exp_pos _).le ht hk hl he

end Debye.Cross

#print axioms Debye.Cross.pin_decay_slices
