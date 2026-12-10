import Migration.RestartDuhamelNonlinearity
import Migration.RestartDuhamelChange
import Mathlib.Topology.MetricSpace.Contracting

noncomputable section
open Set
open scoped NNReal
namespace MigrationGeometry.RestartDuhamel
abbrev Data := lp (fun _ : ℤ=>ℂ) 1

def heatMode {h : ℝ} (n : ℤ) (a : ℂ) : Path h :=
  ⟨fun t=>(Real.exp (-(t:ℝ)*(n:ℝ)^4):ℂ)*a,by fun_prop⟩

private theorem heat_bound {h : ℝ} (n : ℤ) (a : ℂ) : ‖heatMode (h:=h) n a‖≤‖a‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).2
  intro t; change ‖(Real.exp (-(t:ℝ)*(n:ℝ)^4):ℂ)*a‖≤_
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr t.property.1) (by positivity)))

def heat (h : ℝ) (d : Data) : Spectrum h :=
  ⟨fun n=>heatMode n (d n),(lp.memℓp d).mono' (fun n=>heat_bound n (d n))⟩

theorem heat_norm (h : ℝ) (d : Data) : ‖heat h d‖≤‖d‖ :=
  lp.norm_mono (by norm_num : (1:ENNReal)≠0) (fun n=>heat_bound n (d n))

theorem heat_change (h : ℝ) (a b : Data) : ‖heat h a-heat h b‖≤‖a-b‖ := by
  have eqn : heat h a-heat h b=heat h (a-b) := by
    apply Subtype.ext; funext n
    apply ContinuousMap.ext; intro t
    exact (mul_sub (Real.exp (-(t:ℝ)*(n:ℝ)^4):ℂ) (a n) (b n)).symm
  rw [eqn]; exact heat_norm h (a-b)

/-- The coefficient d(n) is (1+n²) times the initial angle coefficient.
The nonlinear forcing uses the actual first and second derivatives and
the zero-mean primitive of the angular stress. -/
def picard {h : ℝ} (hh : 0<h) (d : Data) (x : Spectrum h) :=
  heat h d + lift hh (angleRhs x)

private theorem picard_diff {R h : ℝ} (hh : 0<h) (hR : 0≤R) (d : Data)
    {x y : Spectrum h} (hx : ‖x‖≤R) (hy : ‖y‖≤R) :
    ‖picard hh d x-picard hh d y‖≤
      ((h+Real.sqrt h)*((21*R^2+5*R^4)/2))*‖x-y‖ := by
  rw [picard,picard,add_sub_add_left_eq_sub,mul_assoc]
  exact (lift_change ..).trans
    (mul_le_mul_of_nonneg_left ((rhs_bounds hR).2 x y hx hy) (by positivity))

theorem local_unique {R h : ℝ} (hh : 0<h) (hr : 0≤R) (d : Data)
    (room : ‖d‖+(h+Real.sqrt h)*((7*R^3+R^5)/2)≤R)
    (small : (h+Real.sqrt h)*((21*R^2+5*R^4)/2)<1) :
    ∃! x : Spectrum h, ‖x‖≤R ∧ picard hh d x=x := by
  let K : ℝ≥0 := ⟨(h+Real.sqrt h)*((21*R^2+5*R^4)/2),by positivity⟩
  let S := Metric.closedBall (0:Spectrum h) R
  have mem {x:Spectrum h} : x∈S ↔ ‖x‖≤R := by simp [S,Metric.mem_closedBall]
  have maps : MapsTo (picard hh d) S S := by
    intro x hx;apply mem.mpr
    exact ((norm_add_le ..).trans (add_le_add (heat_norm h d) ((lift_bound ..).trans
      (mul_le_mul_of_nonneg_left ((rhs_bounds hr).1 x (mem.mp hx)) (by positivity))))).trans room
  have contracting : ContractingWith K (maps.restrict (picard hh d) S S) :=
    ⟨small,LipschitzWith.of_dist_le_mul (fun x y=>by
      change dist (picard hh d x) (picard hh d y)≤(K:ℝ)*dist (x:Spectrum h) y
      simp only [dist_eq_norm,K]
      exact picard_diff hh hr d (mem.mp x.property) (mem.mp y.property))⟩
  obtain ⟨x,hx,fx,_,_⟩:=contracting.exists_fixedPoint' Metric.isClosed_closedBall.isComplete maps
    (x:=(0:Spectrum h)) (mem.mpr (by simpa using hr)) (edist_ne_top (0:Spectrum h) (picard hh d 0))
  refine ⟨x,⟨mem.mp hx,fx⟩,?_⟩
  rintro y ⟨hy,fy⟩
  have hxy:=picard_diff hh hr d hy (mem.mp hx)
  rw [fy,fx.eq] at hxy
  by_contra ne
  exact (not_lt_of_ge hxy) (by linarith only [mul_lt_mul_of_pos_right small (norm_pos_iff.mpr (sub_ne_zero.mpr ne))])

theorem short_time (d : Data) : ∃ h : ℝ, ∃ hh : 0<h,
    ∃! x : Spectrum h, ‖x‖≤‖d‖+1 ∧ picard hh d x=x := by
  let R := ‖d‖+1
  have hr : 0≤R := by dsimp [R]; positivity
  let M := (7*R^3+R^5)/2
  let K := (21*R^2+5*R^4)/2
  have hm : 0≤M := by dsimp [M]; positivity
  have hk : 0≤K := by dsimp [K]; positivity
  let C := 1+M+K
  have hc : 1≤C := by dsimp [C]; linarith
  have hcpos : 0<C := lt_of_lt_of_le zero_lt_one hc
  let s := 1/(4*C)
  have hs : 0<s := by dsimp [s]; positivity
  have hsc : s*(4*C)=1 := by dsimp [s]; field_simp [ne_of_gt hcpos]
  have hs1 : s≤1 := by nlinarith only [hsc,mul_nonneg hs.le (sub_nonneg.mpr hc)]
  have hh : 0<s^2 := sq_pos_of_pos hs
  refine ⟨s^2,hh,local_unique hh hr d ?_ ?_⟩
  · change ‖d‖+(s^2+Real.sqrt (s^2))*M≤‖d‖+1
    rw [Real.sqrt_sq hs.le]
    have hp:=mul_le_mul_of_nonneg_right (show s^2+s≤2*s by nlinarith only [mul_nonneg hs.le (sub_nonneg.mpr hs1)]) hm
    have hb:=mul_le_mul_of_nonneg_left (show M≤C by dsimp [C];linarith) (by positivity : 0≤2*s)
    linarith only [hp,hb,hsc]
  · change (s^2+Real.sqrt (s^2))*K<1
    rw [Real.sqrt_sq hs.le]
    have hp:=mul_le_mul_of_nonneg_right (show s^2+s≤2*s by nlinarith only [mul_nonneg hs.le (sub_nonneg.mpr hs1)]) hk
    have hb:=mul_le_mul_of_nonneg_left (show K≤C by dsimp [C];linarith) (by positivity : 0≤2*s)
    linarith only [hp,hb,hsc]

theorem dependence {R h : ℝ} (hh : 0<h) (hr : 0≤R) (a b : Data)
    {x y : Spectrum h} (hx : ‖x‖≤R) (hy : ‖y‖≤R)
    (fx : picard hh a x=x) (fy : picard hh b y=y)
    (small : (h+Real.sqrt h)*((21*R^2+5*R^4)/2)<1) :
    ‖x-y‖≤‖a-b‖/(1-(h+Real.sqrt h)*((21*R^2+5*R^4)/2)) := by
  let K := (h+Real.sqrt h)*((21*R^2+5*R^4)/2)
  have step : ‖x-y‖≤K*‖x-y‖+‖a-b‖ := by
    calc
      ‖x-y‖ ≤ ‖x-picard hh a y‖+‖picard hh a y-y‖ := by
        simpa only [dist_eq_norm] using dist_triangle x (picard hh a y) y
      _ ≤ K*‖x-y‖+‖a-b‖ := by
        apply add_le_add
        · nth_rw 1 [←fx]; exact picard_diff hh hr a hx hy
        · calc
            ‖picard hh a y-y‖ = ‖picard hh a y-picard hh b y‖ :=
              congrArg (fun z=>‖picard hh a y-z‖) fy.symm
            _ = ‖heat h a-heat h b‖ := by unfold picard;congr 1;abel
            _ ≤ _ := heat_change h a b
  apply (le_div_iff₀ (sub_pos.mpr small)).2
  change ‖x-y‖*(1-K)≤‖a-b‖
  linarith only [step]

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.local_unique
#print axioms MigrationGeometry.RestartDuhamel.short_time
#print axioms MigrationGeometry.RestartDuhamel.dependence
