import Migration.QuadraticLaurent

/-! Extraction of one signed middle coefficient from a packed integer. -/

namespace MigrationGeometry.RestartDuhamel.Laurent.EnergyDigit

def read (w k : ℕ) (r : ℤ) : ℤ :=
  ((2*r + ((1:ℤ) <<< (w*k))) >>> (w*k+1)) % ((1:ℤ) <<< w)

private theorem nearest {r t d : ℤ} (hd : 0<d) (h : 2*|r-t*d| < d) :
    (2*r+d)/(2*d)=t := by
  have p : 0<2*d := by positivity
  apply le_antisymm
  · apply Int.le_of_lt_add_one
    apply (Int.ediv_lt_iff_lt_mul p).mpr
    linarith only [h,le_abs_self (r-t*d)]
  · apply (Int.le_ediv_iff_mul_le p).mpr
    linarith only [h,neg_le_abs (r-t*d)]

theorem read_eq {w k : ℕ} {r t y : ℤ} (ht : 0≤t) (hu : t<2^w)
    (h : 2*|r-(t+y*2^w)*(2^w)^k| < (2^w)^k) :
    read w k r=t := by
  rw [read,Int.shiftRight_eq_div_pow,Int.shiftLeft_eq,Int.shiftLeft_eq,
    one_mul,one_mul,pow_succ]
  push_cast
  have d := nearest (by positivity) h
  rw [show (2:ℤ)^(w*k)= (2^w)^k from pow_mul _ _ _,mul_comm _ (2:ℤ),d,
    Int.add_mul_emod_self_right,Int.emod_eq_of_lt ht hu]

theorem read_real {w k : ℕ} {r t y : ℤ} (ht : (0:ℝ)≤t) (hu : (t:ℝ)<2^w)
    (h : 2*|(r:ℝ)-(t+y*2^w)*(2^w)^k| < (2^w)^k) :
    read w k r=t := by
  exact read_eq (y:=y) (by exact_mod_cast ht) (by exact_mod_cast hu) (by exact_mod_cast h)

end MigrationGeometry.RestartDuhamel.Laurent.EnergyDigit
#print axioms MigrationGeometry.RestartDuhamel.Laurent.EnergyDigit.read_real
