import Migration.FourierWienerLaunchActual
import Migration.FourierWienerSeries
import Migration.FourierLaunchActual

noncomputable section
open Set
namespace MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000
open MigrationGeometry.RestartDuhamel
open PhysicalModes OneSided
open MigrationGeometry.RestartDuhamel.ExactInitial MigrationGeometry.RestartDuhamel.ExactInitial.WienerSeries
open MigrationGeometry.NormalJacobi.Rounding.Input.EarlySquare.Slab000
open QuarterHeat

private theorem mode_derivative (l : List ExactInitial.Mode) (n : ℤ) :
    coeff (complexSeries (l.map diffMode)) n=Complex.I*(n:ℂ)*coeff (complexSeries l) n := by
  apply coeff_space
  · exact congrArg Complex.ofReal (by simpa only [zero_add] using series_periodic l 0)
  · intro x;exact (series_derivative l x).ofReal_comp
  · exact Complex.continuous_ofReal.comp (series_smooth _).continuous

private theorem weighted_modes (l : List ExactInitial.Mode) :
    let g := fun n:ℤ=>weight 2048 n*‖coeff (complexSeries l) n‖
    Summable g ∧ ∑' n,g n≤(jetMass 0 l:ℝ)+(2048^2:ℝ)⁻¹*(jetMass 2 l:ℝ) := by
  let a := fun n=>‖coeff (complexSeries l) n‖
  let d := fun n=>‖coeff (complexSeries ((l.map diffMode).map diffMode)) n‖
  let c : ℝ := (2048^2)⁻¹
  have h0 := coeff_mass l
  have h2 := coeff_mass ((l.map diffMode).map diffMode)
  have eqn (n : ℤ) : d n=(n:ℝ)^2*a n := by
    simp only [d,a,mode_derivative,norm_mul,Complex.norm_I,one_mul,Complex.norm_intCast]
    rw [←mul_assoc,←sq,←abs_pow,abs_of_nonneg (sq_nonneg _)]
  have pos (n : ℤ) : 0≤weight 2048 n*a n := mul_nonneg (zero_le_one.trans (le_max_left ..)) (norm_nonneg _)
  have cap (n : ℤ) : weight 2048 n*a n≤a n+c*d n := by
    rw [weight,max_mul_of_nonneg _ _ (norm_nonneg _),one_mul]
    apply max_le (le_add_of_nonneg_right (mul_nonneg (by norm_num [c]) (norm_nonneg _)))
    calc _=c*d n := by rw [eqn];unfold c;ring
         _≤_ := le_add_of_nonneg_left (norm_nonneg _)
  have total : Summable (fun n=>a n+c*d n) := h0.1.add (h2.1.mul_left c)
  have hs:=Summable.of_nonneg_of_le pos cap total
  refine ⟨hs,(hs.tsum_le_tsum cap total).trans ?_⟩
  refine (h0.1.tsum_add (h2.1.mul_left c)).le.trans ?_
  rw [tsum_mul_left]
  exact add_le_add h0.2 (mul_le_mul_of_nonneg_left h2.2 (by norm_num [c]))

def rawJump (x : ℝ) : ℝ := initialAngle x-spatialField angle (2^57) 0 Real.pi 1 x

private theorem raw_series : (fun x=>(rawJump x:ℂ))=fun x=>(denom:ℂ)⁻¹*complexSeries residual x := by
  funext x
  have h:=congrArg Complex.ofReal (value0 x)
  change _=(denom:ℂ)⁻¹*(series residual x:ℂ)
  rw [show (series residual x:ℂ)=(denom:ℂ)*(rawJump x:ℂ) by simpa only [Complex.ofReal_mul,
    Complex.ofReal_natCast,rawJump] using h]
  rw [←mul_assoc,inv_mul_cancel₀ (by norm_num [denom]),one_mul]

theorem raw_jump_wiener :
    let g := fun n:ℤ=>weight 2048 n*‖coeff (fun x=>(rawJump x:ℂ)) n‖
    Summable g ∧ ∑' n,g n≤2/(10:ℝ)^13 := by
  obtain ⟨hs,cap⟩:=weighted_modes residual
  rw [mass0,mass2] at cap
  let g := fun n:ℤ=>weight 2048 n*‖coeff (complexSeries residual) n‖
  have eqw (n : ℤ) : weight 2048 n*‖coeff (fun x=>(rawJump x:ℂ)) n‖=(denom:ℝ)⁻¹*g n := by
    rw [raw_series,coeff,fourierCoeffOn.const_mul,norm_mul,norm_inv,Complex.norm_natCast]
    dsimp only [g,coeff];ring
  change Summable _ ∧ _≤_
  simp_rw [eqw]
  refine ⟨hs.mul_left _,?_⟩
  rw [tsum_mul_left]
  exact (mul_le_mul_of_nonneg_left cap (by positivity)).trans (by norm_num [denom])

theorem actual_initial_wiener {a b : ℝ} (D : ClosedMaterial a b) (ab : a<b)
    (per : D.period=PhysicalModes.period) (start : D.position a=curve) :
    let g := fun n:ℤ=>weight 2048 n*‖coeff (fun x=>
      ((launchPhase D ab x-(spatialField angle (2^57) 0 Real.pi 1 x+Real.pi):ℝ):ℂ)) n‖
    Summable g ∧ ∑' n,g n≤201/(10:ℝ)^12 := by
  obtain ⟨hc,bc⟩:=launch_correction_wiener D ab per start
  obtain ⟨hr,br⟩:=raw_jump_wiener
  let F := fun x=>(launchCorrection D ab x:ℂ)
  let G := fun x=>(rawJump x:ℂ)
  have cf : Continuous F := Complex.continuous_ofReal.comp
    ((launch_regular_periodic D ab per).1.continuous.sub (continuous_const.add (raw_smooth referenceModes).continuous))
  have cg : Continuous G := by
    change Continuous (fun x=>(rawJump x:ℂ))
    rw [raw_series]
    exact continuous_const.mul (Complex.continuous_ofReal.comp (series_smooth _).continuous)
  have e : (fun x=>((launchPhase D ab x-(spatialField angle (2^57) 0 Real.pi 1 x+Real.pi):ℝ):ℂ))=
      fun x=>F x+G x := by
    funext x
    simp only [F,G,launchCorrection,rawJump,Complex.ofReal_sub,Complex.ofReal_add];ring
  rw [e]
  let w := fun n:ℤ=>weight 2048 n
  have pos (n : ℤ) : 0≤w n := zero_le_one.trans (le_max_left ..)
  have bounds (n : ℤ) : w n*‖coeff (fun x=>F x+G x) n‖≤w n*‖coeff F n‖+w n*‖coeff G n‖ := by
    rw [WienerSeries.coeff_add n cf cg,←mul_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le ..) (pos n)
  have all := hc.add hr
  have hs:=Summable.of_nonneg_of_le (fun n=>mul_nonneg (pos n) (norm_nonneg _)) bounds all
  refine ⟨hs,(hs.tsum_le_tsum bounds all).trans ?_⟩
  refine (hc.tsum_add hr).le.trans ?_
  exact (add_le_add bc br).trans (by norm_num)

end MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.actual_initial_wiener
