import Migration.QuarterLaurentResidual
import Migration.QuarterLaurentMass
import Migration.QuarterSlopeNumerator

/-! The exact archived slope numerator bounds the full two-variable Wiener
mass. The argument tolerates coinciding modes and zero coefficients. -/

noncomputable section
namespace MigrationGeometry.RestartDuhamel.Laurent
set_option maxHeartbeats 800000

theorem twist_add (σ : ℤ → ℂ) (p q : Series) : twist σ (p+q) = twist σ p + twist σ q := by
  unfold twist
  exact Finsupp.sum_add_index' (by simp) (by simp [mul_add,Finsupp.single_add])

theorem twist_single (σ : ℤ → ℂ) (k : ℤ×ℤ) (a : ℂ) :
    twist σ (Finsupp.single k a) = Finsupp.single k (σ k.2*a) := by
  unfold twist
  rw [Finsupp.sum_single_index (by simp)]

theorem dx_scale (a : ℂ) (p : Series) : dx (scale a p) = scale a (dx p) := by
  unfold dx scale
  induction p using Finsupp.induction with
  | zero => simp [twist]
  | single_add k z p _ _ ih => simp only [twist_add,twist_single,ih,mul_left_comm a]

theorem mass_single (k : ℤ×ℤ) (z : ℂ) : mass (Finsupp.single k z) = ‖z‖ := by
  rw [mass,Finsupp.sum_single_index (by simp)]

theorem mass_scale (a : ℂ) (p : Series) : mass (scale a p) ≤ ‖a‖ * mass p := by
  have ep (k : ℤ×ℤ) : scale a p k = a * p k := by
    unfold scale
    induction p using Finsupp.induction with
    | zero => simp [twist]
    | single_add l z p _ _ ih =>
      rw [twist_add,twist_single,Finsupp.add_apply,Finsupp.add_apply,ih,mul_add]
      by_cases e : l=k <;> simp [e]
  have sub : (scale a p).support ⊆ p.support := by
    intro k
    contrapose!
    simp only [Finsupp.notMem_support_iff,ep]
    intro e
    simp [e]
  unfold mass
  rw [Finsupp.sum_of_support_subset _ sub _ (by simp),Finsupp.mul_sum]
  simp only [Finsupp.sum,ep,norm_mul,le_refl]

theorem convolve_left_add (p q r : Series) :
    convolve (p+q) r = convolve p r + convolve q r := by
  unfold convolve
  apply Finsupp.sum_add_index'
  · simp
  · intro k z w
    simp only [add_mul,Finsupp.single_add,Finsupp.sum_add]

theorem convolve_single (k : ℤ×ℤ) (a : ℂ) (q : Series) :
    convolve (Finsupp.single k a) q =
      q.sum fun l z => Finsupp.single (k+l) (a*z) := by
  unfold convolve
  rw [Finsupp.sum_single_index (by simp)]

theorem dx_time_product (j : ℤ) (a : ℂ) (q : Series) :
    dx (convolve (Finsupp.single (j,0) a) q) = convolve (Finsupp.single (j,0) a) (dx q) := by
  rw [convolve_single,convolve_single]
  unfold dx twist
  rw [Finsupp.sum_sum_index (by simp) (by simp [mul_add,Finsupp.single_add]),
    Finsupp.sum_sum_index (by simp) (by simp [mul_add,Finsupp.single_add])]
  apply Finsupp.sum_congr
  intro k _
  rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
  simp only [Prod.snd_add,zero_add]
  congr 1
  ring

end MigrationGeometry.RestartDuhamel.Laurent

namespace MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000
open MigrationGeometry.RestartDuhamel Laurent
open MigrationGeometry.NormalJacobi.Rounding.Input.EarlySquare.Slab000
set_option maxHeartbeats 800000

private theorem mass_harmonic (j : ℕ) : mass (harmonic j) ≤ 1 := by
  unfold harmonic
  apply (mass_add ..).trans
  rw [mass_single,mass_single]
  norm_num

private theorem dx_harmonic (j : ℕ) (p : Series) :
    dx (convolve (harmonic j) p) = convolve (harmonic j) (dx p) := by
  unfold harmonic
  rw [convolve_left_add,convolve_left_add]
  change twist _ _ = _
  rw [twist_add]
  exact congrArg₂ (·+·) (dx_time_product _ _ _) (dx_time_product _ _ _)

private theorem spatial_derivative_bound (a : Raw) :
    mass (dx (spatialPair a)) ≤ (2*a.space*(a.re.natAbs+a.im.natAbs):ℕ) := by
  by_cases e : a.space=0
  · simp [dx,spatialPair,e,twist_single,mass]
  rw [spatialPair,if_neg e,dx,twist_add,twist_single,twist_single]
  apply (mass_add ..).trans
  rw [mass_single,mass_single]
  simp only [norm_mul,Complex.norm_I,one_mul,Int.cast_natCast,Int.cast_neg,norm_neg,
    Complex.norm_natCast]
  apply le_trans (b:=(a.space:ℝ)*(‖(a.re:ℂ)‖+‖(a.im:ℂ)*Complex.I‖)+
    (a.space:ℝ)*(‖(a.re:ℂ)‖+‖(a.im:ℂ)*Complex.I‖))
  · exact add_le_add (mul_le_mul_of_nonneg_left (norm_add_le ..) (by positivity))
      (mul_le_mul_of_nonneg_left (norm_sub_le ..) (by positivity))
  · simp only [norm_mul,Complex.norm_I,mul_one,Complex.norm_intCast,Nat.cast_mul,
      Nat.cast_add,Nat.cast_ofNat,Nat.cast_natAbs,Int.cast_abs]
    exact le_of_eq (by ring)

private theorem list_derivative_bound (l : List Raw) :
    mass (dx (l.map fun a => convolve (harmonic a.time) (spatialPair a)).sum) ≤
      (slopeNumerator l:ℝ) := by
  induction l with
  | nil => simp [dx,twist,mass,slopeNumerator]
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons]
    have ad (p q : Series) : dx (p+q)=dx p+dx q := twist_add _ _ _
    rw [ad,dx_harmonic]
    have num : slopeNumerator (a::l) = 2*a.space*(a.re.natAbs+a.im.natAbs) + slopeNumerator l :=
      rfl
    rw [num,Nat.cast_add]
    apply (mass_add ..).trans
    refine add_le_add ((mass_convolve ..).trans ?_) ih
    exact (mul_le_of_le_one_left (mass_nonneg _) (mass_harmonic _)).trans
      (spatial_derivative_bound a)

theorem slope_series_bound :
    mass slopeSeries ≤ 321671330154237261912 / 2^58 := by
  unfold slopeSeries archiveSeries joint
  rw [dx_scale]
  apply (mass_scale ..).trans
  apply (mul_le_mul_of_nonneg_left (list_derivative_bound angle) (norm_nonneg _)).trans
  rw [slope_numerator]
  norm_num

end MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.slope_series_bound
