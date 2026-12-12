import Migration.FourierLaunchFourthChain

noncomputable section
namespace MigrationGeometry.RestartDuhamel.ExactInitial
open Flow PhysicalModes MaterialGauge OneSided ProjectedAngle FourthChain
set_option maxHeartbeats 600000

theorem launch_fourth_bound {a b : ℝ} (D : ClosedMaterial a b) (ab : a<b)
    (per : D.period=PhysicalModes.period) (start : D.position a=curve) (x : ℝ) :
    |iteratedDeriv 4 (launchPhase D ab) x|≤10^13 := by
  let p := materialPhase D ab
  let k := reciprocal (-discarded)
  let A := fun x=> (k (p x)).re-1
  let S := fun x=> (k (p x)).im
  let M := fun x=>metricFactor (p x)
  let L := launchLabel D ab
  let U := fun x=>rawSlope (L x)
  let V := fun x=>rawSecond (L x)
  let W := fun x=>rawThird (L x)
  let Y := fun x=>rawFourth (L x)
  have dp (x : ℝ) : HasDerivAt p (U x*M x) x := materialPhase_derivative D ab per start x
  have dl (x : ℝ) : HasDerivAt L (M x) x := launchLabel_density D ab per start x
  have dk (t : ℝ) : HasDerivAt k (-Complex.I*k t*(k t-1)) t :=
    reciprocal_derivative negative_mean_small t
  have dA (x : ℝ) : HasDerivAt A (S x*M x*U x+2*A x*S x*M x*U x) x := by
    apply (((Complex.reCLM.hasFDerivAt.comp_hasDerivAt (p x) (dk _)).sub_const 1).comp x (dp x)).congr_deriv
    simp [A,S,Complex.mul_re,Complex.mul_im]
    ring
  have dS (x : ℝ) : HasDerivAt S (S x^2*M x*U x+(-1)*A x*M x*U x+(-1)*A x^2*M x*U x) x := by
    apply ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt (p x) (dk _)).comp x (dp x)).congr_deriv
    simp [A,S,Complex.mul_re,Complex.mul_im]
    ring
  have dM (x : ℝ) : HasDerivAt M (S x*M x^2*U x) x := by
    apply ((inverseDensity_derivative negative_mean_small (launchRadius/8) _).comp x (dp x)).congr_deriv
    dsimp only [M,S,k,metricFactor]
    ring
  have dU (x : ℝ) : HasDerivAt U (M x*V x) x := by
    exact ((slope_deriv (L x)).comp x (dl x)).congr_deriv (mul_comm ..)
  have dV (x : ℝ) : HasDerivAt V (M x*W x) x := by
    exact ((second_deriv (L x)).comp x (dl x)).congr_deriv (mul_comm ..)
  have dW (x : ℝ) : HasDerivAt W (M x*Y x) x := by
    exact ((third_deriv (L x)).comp x (dl x)).congr_deriv (mul_comm ..)
  have j1 (x : ℝ) : HasDerivAt (launchPhase D ab) (jet1 A S M U V W Y x) x := by
    apply ((corrected_derivative negative_mean_small _).comp x (dp x)).congr_deriv
    dsimp only [A,k,jet1]
    ring
  have j2:=dJet1 A S M U V W Y dA dM dU
  have j3:=dJet2 A S M U V W Y dA dS dM dU dV
  have j4:=dJet3 A S M U V W Y dA dS dM dU dV dW
  have near : ‖k (p x)-1‖≤1/(100:ℝ) := by
    apply (reciprocal_offset negative_mean_small _).trans
    rw [norm_neg]
    apply (div_le_iff₀ (sub_pos.mpr discarded_lt_one)).mpr
    linarith only [discarded_le_1296e36]
  have ha : |A x|≤1/100 := by simpa [A] using (Complex.abs_re_le_norm (k (p x)-1)).trans near
  have hs : |S x|≤1/100 := by simpa [S] using (Complex.abs_im_le_norm (k (p x)-1)).trans near
  have hm : |M x|≤2 := by
    have h := (certified_initial_metric D ab per start x).2.2.1
    change |deriv L x-1|≤_ at h
    rw [(dl x).deriv] at h
    obtain ⟨lo,hi⟩:=abs_le.mp h
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  rw [show (4:ℕ)=0+1+1+1+1 by decide,iteratedDeriv_succ,iteratedDeriv_succ,
    iteratedDeriv_succ,iteratedDeriv_succ,iteratedDeriv_zero]
  rw [show deriv (launchPhase D ab)=_ from funext (fun z=>(j1 z).deriv),
    show deriv (jet1 A S M U V W Y)=_ from funext (fun z=>(j2 z).deriv),
    show deriv (jet2 A S M U V W Y)=_ from funext (fun z=>(j3 z).deriv),(j4 x).deriv]
  exact jet4_bound A S M U V W Y x ha hs hm (slope_bound _) (second_bound _) (third_bound _) (fourth_bound _)

end MigrationGeometry.RestartDuhamel.ExactInitial
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.launch_fourth_bound
