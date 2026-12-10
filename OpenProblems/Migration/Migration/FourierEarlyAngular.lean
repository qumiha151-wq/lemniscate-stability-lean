import Migration.FourierEarlySquareIntegral

noncomputable section
namespace MigrationGeometry.NormalJacobi.Rounding.Input.EarlySquare

def earlyClocks : List (ℕ×ℕ) := [
  (4096,1057748),
  (4096,1057804),
  (4096,1057859),
  (4096,1057914),
  (4096,1057969),
  (4096,1058024),
  (4096,1058080),
  (4096,1058135),
  (4096,1058412),
  (4096,1059145),
  (4096,1059879),
  (4096,1060614),
  (4096,1061530),
  (4096,1063085),
  (4096,1064643),
  (4096,1066203),
  (4096,1067742),
  (4096,1069105),
  (4096,1070470),
  (4096,1071838),
  (4096,1073188),
  (4096,1073188),
  (4096,1072446),
  (4096,1071704),
  (4096,1070964),
  (4096,1070223),
  (4096,1063798),
  (4096,1056806),
  (4096,1049861),
  (4096,1042960),
  (4096,1073059),
  (4096,1053209),
  (4096,1033726),
  (4096,970275),
  (4096,985296),
  (4096,952301),
  (4096,920412),
  (4096,850724),
  (4096,824755),
  (4096,777003),
  (4096,754919),
  (4096,733463),
  (4096,718042),
  (4096,708754),
  (4096,699586),
  (4096,690537)]

theorem clocks_checked : earlyClocks.length=46 ∧ earlyClocks.all (fun z=>decide (0<z.1 ∧ 160*z.1≤z.2))=true := by decide +kernel

theorem real_clock {a b : ℕ} (pair : (a,b)∈earlyClocks) : 0<(a:ℝ)/b ∧ (a:ℝ)/b≤1/160 := by
  obtain ⟨h,k⟩ : 0<a ∧ 160*a≤b := of_decide_eq_true (List.all_eq_true.mp clocks_checked.2 (a,b) pair)
  have hp : (0:ℝ)<b := by exact_mod_cast (show 0<b by omega)
  have ha : (0:ℝ)<a := by exact_mod_cast h
  have cap : 160*(a:ℝ)≤b := by exact_mod_cast k
  exact ⟨div_pos ha hp,(div_le_iff₀ hp).mpr (by linarith only [cap])⟩

/-- Angular errors on the first 46 slabs pay a one ten-thousandth tolerance
in each of the two normalized curvature quantities. -/
theorem angular_errors {c v w V W : ℝ} (clock : 0<c ∧ c≤1/160)
    (first : |v-V|≤1/64) (second : |w-W|≤5/2) :
    |c*v-c*V|≤1/10000 ∧ |c^2*w-c^2*W|≤1/10000 := by
  have q : c^2≤(1/160:ℝ)^2 := pow_le_pow_left₀ clock.1.le clock.2 2
  rw [←mul_sub,abs_mul,abs_of_pos clock.1,←mul_sub,abs_mul,abs_of_nonneg (sq_nonneg c)]
  exact ⟨(mul_le_mul clock.2 first (abs_nonneg _) (by norm_num)).trans (by norm_num),
    (mul_le_mul q second (abs_nonneg _) (by positivity)).trans (by norm_num)⟩

end MigrationGeometry.NormalJacobi.Rounding.Input.EarlySquare
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.EarlySquare.angular_errors
