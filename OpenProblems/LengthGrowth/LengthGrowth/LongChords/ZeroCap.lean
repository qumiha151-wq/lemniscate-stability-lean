import LengthGrowth.LongChords.ZeroPairing

/-! # Geometry and differential estimates for a smoothed cap -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 512

namespace LengthGrowth.LongChords.Recovery.Material.Zero

section
open LengthGrowth ActualFlow ActualFlow.ForwardImmersion
open Evolution Evolution.Sequence Label Label.Geometry Frenet

variable {P ξ K M R ε c d t s m a b u v x y h k C T A D r z : ℝ} {p : Flow T K M}
open PhaseLimit Planar Average
variable {δ θ β ρ u₀ v₀ B : ℝ} {f g F₀ F₁ F₂ P₁ P₂ : ℝ → ℝ}

namespace Cap

def size (d x y : ℝ) := √(x^2+y^2+d^2)
def phi (k d x y : ℝ) := PhaseLimit.cap k (size d x y)
def grad (k d x y : ℝ) := PhaseLimit.slope k (size d x y)*x/size d x y
def plus (k d x y : ℝ) := phi k d x y + (grad k d x y*x + grad k d y x*y)
def minus (k d x y : ℝ) := 2*phi k d x y-plus k d x y

theorem swap (d x y) : size d x y=size d y x := by unfold size;rw [add_comm (x^2)]
theorem size_sq (d x y) : size d x y^2=x^2+y^2+d^2 := Real.sq_sqrt (by positivity)
theorem size_nn (d x y) : 0≤size d x y := Real.sqrt_nonneg _
theorem size_lo (d x y) : |d|≤size d x y := by
  apply le_of_sq_le_sq _ (size_nn ..)
  rw [sq_abs,size_sq];exact le_add_of_nonneg_left (by positivity)
theorem size_x (d x y) : |x|≤size d x y := by
  apply le_of_sq_le_sq _ (size_nn ..)
  rw [sq_abs,size_sq];nlinarith [sq_nonneg y,sq_nonneg d]
theorem size_pos (e : 0<d) (x y) : 0<size d x y :=
  e.trans_le ((le_abs_self _).trans (size_lo ..))

theorem size_add (d x y a b c : ℝ) :
    size (d+a) (x+b) (y+c) ≤ size d x y + size a b c := by
  have i := size_nn d x y
  have j := size_nn a b c
  have z : x*b+y*c+d*a≤size d x y*size a b c := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,size_sq,size_sq]
    nlinarith only [sq_nonneg (x*c-y*b),sq_nonneg (x*a-d*b),sq_nonneg (y*a-d*c)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [size_sq,add_sq (size d x y),size_sq,size_sq]
  linarith

theorem val_bounds (l : 0<k) (u : ℝ) :
    0≤PhaseLimit.cap k u ∧ PhaseLimit.cap k u≤1/k := by
  unfold PhaseLimit.cap
  constructor
  · positivity
  rw [div_le_div_iff₀ (by positivity) l]
  linarith

theorem split_id (k : ℝ) (i : 0≤u) :
    splitCost k u=PhaseLimit.cap k u+u*PhaseLimit.slope k u := by
  unfold splitCost PhaseLimit.slope
  rcases i.eq_or_lt with rfl|i
  · simp
  have := Real.sqrt_pos.mpr i
  congr 1
  by_cases h : 1+k*√u=0
  · simp [h]
  field_simp
  rw [Real.sq_sqrt i.le]

theorem slope_bounds (l : 0<k) (i : 0≤u) :
    0≤PhaseLimit.slope k u ∧ u*PhaseLimit.slope k u≤PhaseLimit.cap k u/2 := by
  refine ⟨by unfold PhaseLimit.slope;positivity,?_⟩
  rw [eq_sub_iff_add_eq'.mpr (split_id k i).symm]
  unfold splitCost PhaseLimit.cap
  have y : 0<1+k*√u := by positivity
  field_simp
  nlinarith [mul_nonneg l.le (sq_nonneg (√u))]

theorem split_bounds (l : 0<k) (i : 0≤u) :
    0≤splitCost k u ∧ splitCost k u≤2/k := by
  rw [split_id _ i]
  obtain ⟨p,q⟩ := val_bounds l u
  obtain ⟨a,b⟩ := slope_bounds l i
  exact ⟨by positivity,by rw [show 2/k=1/k+1/k by ring];linarith⟩
end Cap

end

/-! ## Sign of the regularized crossing cost -/

section
open LengthGrowth ActualFlow ActualFlow.ForwardImmersion
open Evolution Evolution.Sequence Label Label.Geometry Frenet

variable {P ξ K M R ε c d t s m a b u v x y h k C T A D r z : ℝ} {p : Flow T K M}
open PhaseLimit Planar Average
variable {δ θ β ρ u₀ v₀ B : ℝ} {f g F₀ F₁ F₂ P₁ P₂ : ℝ → ℝ}

namespace Cap

theorem plus_bounds (l : 0<k) (d x y : ℝ) :
    phi k d x y≤plus k d x y ∧ plus k d x y≤splitCost k (size d x y) := by
  have n := size_nn d x y
  have h := (slope_bounds l n).1
  unfold plus grad phi
  rw [swap d y x,split_id _ n]
  have e : x^2+y^2≤size d x y^2 := by rw [size_sq];nlinarith [sq_nonneg d]
  rw [show PhaseLimit.slope k (size d x y)*x/size d x y*x +
      PhaseLimit.slope k (size d x y)*y/size d x y*y =
      (x^2+y^2)*PhaseLimit.slope k (size d x y)/size d x y by ring]
  refine ⟨le_add_of_nonneg_right (by positivity),add_le_add le_rfl ?_⟩
  rcases n.eq_or_lt with i|i
  · rw [←i,zero_mul,div_zero]
  rw [div_le_iff₀ i]
  exact (mul_le_mul_of_nonneg_right e h).trans_eq (by ring)

theorem plus_range (l : 0<k) (d x y : ℝ) :
    0≤plus k d x y ∧ plus k d x y≤2/k :=
  ⟨(val_bounds l _).1.trans (plus_bounds l d x y).1,
    (plus_bounds l d x y).2.trans (split_bounds l (size_nn ..)).2⟩

theorem minus_range (l : 0<k) (d x y : ℝ) :
    phi k d x y/2≤minus k d x y ∧ minus k d x y≤1/k := by
  obtain ⟨a,b⟩ := plus_bounds l d x y
  have u := size_nn d x y
  rw [split_id _ u] at b
  have f := (slope_bounds l u).2
  have g := (val_bounds l (size d x y)).2
  unfold minus phi
  unfold phi at a
  constructor <;> linarith

theorem crossing (l : 0<k) (d x y a b c : ℝ) :
    plus k (d+a) (x+b) (y+c)≤splitCost k (size d x y)+splitCost k (size a b c) :=
  (plus_bounds l _ _ _).2.trans ((cost_mono l.le (size_add ..)).trans
    (cost_subadd l.le (size_nn ..) (size_nn ..)))

theorem scale_size (i : 0≤v) (d x y : ℝ) :
    size (v*d) (v*x) (v*y)=v*size d x y := by
  unfold size
  rw [show (v*x)^2+(v*y)^2+(v*d)^2=v^2*(x^2+y^2+d^2) by ring,
    Real.sqrt_mul (sq_nonneg v),Real.sqrt_sq i]

theorem csize {E : Type*} [TopologicalSpace E] {f g a : E → ℝ}
    (i : Continuous a) (j : Continuous f) (p : Continuous g) :
    Continuous (fun x => size (a x) (f x) (g x)) :=
  (((j.pow 2).add (p.pow 2)).add (i.pow 2)).sqrt

theorem cphi {E : Type*} [TopologicalSpace E] {f g a : E → ℝ} (l : 0<k)
    (i : Continuous a) (j : Continuous f) (p : Continuous g) :
    Continuous (fun x => phi k (a x) (f x) (g x)) :=
  (cap_continuous l.le).comp (csize i j p)

theorem cgrad {E : Type*} [TopologicalSpace E] {f g : E → ℝ} (l : 0<k) (e : 0<d)
    (j : Continuous f) (p : Continuous g) :
    Continuous (fun x => grad k d (f x) (g x)) := by
  have n := csize (a:=fun _ => d) continuous_const j p
  have s : Continuous (fun x => PhaseLimit.slope k (size d (f x) (g x))) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    exact ((cap_derivatives l.le (size_pos e (f x) (g x))).2.continuousAt.tendsto.comp (n.tendsto x))
  exact (s.mul j).div n fun x => (size_pos e _ _).ne'

theorem cplus {E : Type*} [TopologicalSpace E] {f g : E → ℝ} (l : 0<k) (e : 0<d)
    (j : Continuous f) (p : Continuous g) :
    Continuous (fun x => plus k d (f x) (g x)) :=
  (cphi l continuous_const j p).add (((cgrad l e j p).mul j).add ((cgrad l e p j).mul p))
end Cap

end

/-! ## First and second derivatives of the capped density -/

section
open LengthGrowth ActualFlow ActualFlow.ForwardImmersion
open Evolution Evolution.Sequence Label Label.Geometry Frenet

variable {P ξ K M R ε c d t s m a b u v x y h k C T A D r z : ℝ} {p : Flow T K M}
open PhaseLimit Planar Average
variable {δ θ β ρ u₀ v₀ B : ℝ} {f g F₀ F₁ F₂ P₁ P₂ : ℝ → ℝ}

namespace Cap

def tang (k u : ℝ) := PhaseLimit.slope k u/u
def bendCoeff (k u : ℝ) := (PhaseLimit.second k u - tang k u)/u^2
def linear (k d x y a b : ℝ) := tang k (size d x y)*a +
  bendCoeff k (size d x y)*x*(x*a+y*b)

theorem dsize (i : HasDerivAt f a t) (j : HasDerivAt g b t) (p : 0<size d (f t) (g t)) :
    HasDerivAt (fun s => size d (f s) (g s)) ((f t*a+g t*b)/size d (f t) (g t)) t := by
  have n : 0<(f t)^2+(g t)^2+d^2 := by rw [←size_sq];positivity
  apply (((i.pow 2).add (j.pow 2)).add_const (d^2) |>.sqrt n.ne').congr_deriv
  unfold size
  norm_num
  ring

theorem dphi (l : 0<k) (e : 0<d) (i : HasDerivAt f a t) (j : HasDerivAt g b t) :
    HasDerivAt (fun s => phi k d (f s) (g s))
      (grad k d (f t) (g t)*a+grad k d (g t) (f t)*b) t := by
  have p := size_pos e (f t) (g t)
  apply ((cap_derivatives l.le p).1.comp t (dsize i j p)).congr_deriv
  unfold grad
  rw [swap d (g t) (f t)]
  ring

theorem dtang (l : 0<k) (i : 0<u) :
    HasDerivAt (tang k) (bendCoeff k u*u) u := by
  apply ((cap_derivatives l.le i).2.div (hasDerivAt_id' u) i.ne').congr_deriv
  unfold bendCoeff tang
  field_simp

theorem dgrad' (l : 0<k) (i : HasDerivAt f a t) (j : HasDerivAt g b t)
    (p : 0<size d (f t) (g t)) :
    HasDerivAt (fun s => grad k d (f s) (g s)) (linear k d (f t) (g t) a b) t := by
  have r := ((dtang l p).comp t (dsize i j p)).mul i
  rw [show (fun s => grad k d (f s) (g s)) =
      fun s => tang k (size d (f s) (g s))*f s by funext;unfold grad tang;ring]
  apply r.congr_deriv
  change bendCoeff k (size d (f t) (g t))*size d (f t) (g t) * _ * _ + _ = _
  simp only [Function.comp_apply,linear]
  field_simp
  ring

theorem dgrad (l : 0<k) (e : 0<d) (i : HasDerivAt f a t) (j : HasDerivAt g b t) :
    HasDerivAt (fun s => grad k d (f s) (g s)) (linear k d (f t) (g t) a b) t :=
  dgrad' l i j (size_pos e _ _)

theorem second_bounds (l : 0<k) (p : 0<u) : PhaseLimit.second k u≤0 ∧
    -PhaseLimit.second k u*u^2≤PhaseLimit.cap k u := by
  constructor
  · unfold PhaseLimit.second
    exact div_nonpos_of_nonpos_of_nonneg (by exact neg_nonpos.mpr (by positivity)) (by positivity)
  have g := Real.sqrt_pos.mpr p
  unfold PhaseLimit.second PhaseLimit.cap
  generalize z : √u=v at *
  have h : v^2=u := by rw [←z,Real.sq_sqrt p.le]
  rw [←h]
  field_simp
  nlinarith [mul_nonneg l.le g.le]
end Cap

end

/-! ## Uniform radial estimates for the first and second derivatives -/

section
open LengthGrowth ActualFlow ActualFlow.ForwardImmersion
open Evolution Evolution.Sequence Label Label.Geometry Frenet

variable {P ξ K M R ε c d t s m a b u v x y h k C T A D r z : ℝ} {p : Flow T K M}
open PhaseLimit Planar Average
variable {δ θ β ρ u₀ v₀ B : ℝ} {f g F₀ F₁ F₂ P₁ P₂ : ℝ → ℝ}

namespace Cap

theorem grad_est (l : 0<k) (p : 0<size d x y) :
    |grad k d x y|≤(1/k)/size d x y := by
  have f := (val_bounds l (size d x y)).2
  obtain ⟨j,z⟩ := slope_bounds l p.le
  unfold grad
  rw [abs_div,abs_mul,abs_of_pos p,abs_of_nonneg j]
  apply div_le_div_of_nonneg_right _ p.le
  have h := mul_le_mul_of_nonneg_left (size_x d x y) j
  linarith [mul_nonneg p.le j]

theorem grad_cap (l : 0<k) (e : 0<d) (x y) : |grad k d x y|≤(1/k)/d :=
  (grad_est l (size_pos e _ _)).trans (div_le_div_of_nonneg_left
    (by positivity) e ((le_abs_self d).trans (size_lo ..)))

theorem coeff_bound (l : 0<k) (p : 0<u) :
    |tang k u|+|bendCoeff k u| *u^2≤(3/k)/u^2 := by
  obtain ⟨a,b⟩ := slope_bounds l p.le
  obtain ⟨j,r⟩ := second_bounds l p
  have q := (val_bounds l u).2
  have i : 0≤tang k u := div_nonneg a p.le
  have z : bendCoeff k u≤0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (j.trans i)) (sq_nonneg _)
  rw [abs_of_nonneg i,abs_of_nonpos z,le_div_iff₀ (sq_pos_of_pos p)]
  unfold bendCoeff tang
  rw [show (PhaseLimit.slope k u/u+ -((PhaseLimit.second k u-PhaseLimit.slope k u/u)/u^2)*u^2)*u^2 =
    2*(u*PhaseLimit.slope k u)+ -PhaseLimit.second k u*u^2 by field_simp;ring]
  rw [show 3/k=3*(1/k) by ring]
  linarith [show 0<1/k by positivity]

theorem linear_est (l : 0<k) (p : 0<size d x y) (a b) :
    |linear k d x y a b|≤(3/k)/size d x y^2*(|a|+|b|) := by
  have i := size_x d x y
  have j := size_x d y x
  rw [swap d y x] at j
  have t : |x*a+y*b|≤size d x y*(|a|+|b|) := by
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,mul_add]
    exact add_le_add (by gcongr) (by gcongr)
  unfold linear
  refine (abs_add_le _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right (coeff_bound l p) (show 0≤|a|+|b| by positivity)))
  rw [abs_mul,abs_mul,abs_mul,add_mul]
  refine add_le_add (mul_le_mul_of_nonneg_left (by simp) (abs_nonneg _)) ?_
  rw [show |bendCoeff k (size d x y)| *size d x y^2*(|a|+|b|)=
    |bendCoeff k (size d x y)| *size d x y*(size d x y*(|a|+|b|)) by ring]
  gcongr

theorem linear_cap (l : 0<k) (e : 0<d) (x y a b) :
    |linear k d x y a b|≤(3/k)/d^2*(|a|+|b|) := by
  refine (linear_est l (size_pos e _ _) a b).trans ?_
  have := (le_abs_self d).trans (size_lo d x y)
  gcongr
end Cap

end

/-! ## Controlling the gradient on a chord of velocities -/

section
open LengthGrowth ActualFlow ActualFlow.ForwardImmersion
open Evolution Evolution.Sequence Label Label.Geometry Frenet

variable {P ξ K M R ε c d t s m a b u v x y h k C T A D r z : ℝ} {p : Flow T K M}
open PhaseLimit Planar Average
variable {δ θ β ρ u₀ v₀ B : ℝ} {f g F₀ F₁ F₂ P₁ P₂ : ℝ → ℝ}

namespace Cap

def mix (x y t : ℝ) := x+t*(y-x)

theorem dmix (x y t) : HasDerivAt (mix x y) (y-x) t := by
  simpa only [one_mul] using! ((hasDerivAt_id' t).mul_const (y-x)).const_add x

theorem grad_step (l : 0<k) (e : 0<d) (p : 0<r)
    (h : ∀ t∈unitSeg,r≤size d (mix x a t) (mix y b t)) :
    |grad k d a b-grad k d x y|≤(3/k)/r^2*(|a-x|+|b-y|) := by
  have i (t) := dgrad l e (dmix x a t) (dmix y b t)
  have j (t) (u : t∈Ico (0:ℝ) 1) :
      ‖linear k d (mix x a t) (mix y b t) (a-x) (b-y)‖≤(3/k)/r^2*(|a-x|+|b-y|) := by
    rw [Real.norm_eq_abs]
    refine (linear_est l (size_pos e _ _) _ _).trans ?_
    have := h t (Ico_subset_Icc_self u)
    gcongr
  have s := norm_image_sub_le_of_norm_deriv_le_segment' (fun t _ => (i t).hasDerivWithinAt)
    j 1 (right_mem_Icc.mpr zero_le_one)
  simpa [mix,Real.norm_eq_abs] using s

theorem grad_lip (l : 0<k) (e : 0<d) (x y a b) :
    |grad k d a b-grad k d x y|≤(3/k)/d^2*(|a-x|+|b-y|) :=
  grad_step l e e fun _ _ => (le_abs_self d).trans (size_lo ..)

theorem grad_zero (l : 0<k) (p : 0<size 0 x y) :
    Tendsto (fun d => grad k d x y) (𝓝 0) (𝓝 (grad k 0 x y)) := by
  have i := (csize (f:=fun _ => x) (g:=fun _ => y)
    continuous_id' continuous_const continuous_const).tendsto 0
  exact (((cap_derivatives l.le p).2.continuousAt.tendsto.comp i).mul_const x).div i p.ne'

theorem linear_zero (l : 0<k) (p : 0<size 0 x y) (a b) :
    Tendsto (fun d => linear k d x y a b) (𝓝 0) (𝓝 (linear k 0 x y a b)) := by
  have i := (csize (f:=fun _ => x) (g:=fun _ => y)
    continuous_id' continuous_const continuous_const).tendsto 0
  have t := (dtang l p).continuousAt.tendsto.comp i
  have f : ContinuousAt (PhaseLimit.second k) (size 0 x y) := by
    have := Real.sqrt_pos.mpr p
    unfold PhaseLimit.second
    fun_prop (disch:=positivity)
  have g := ((f.tendsto.comp i).sub t).div (i.pow 2) (by simpa using p.ne')
  exact (t.mul_const a).add ((g.mul_const x).mul_const _)
end Cap

end

end LengthGrowth.LongChords.Recovery.Material.Zero

#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.size_add
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.split_bounds
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.crossing
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.minus_range
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.dphi
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.dgrad
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.grad_est
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.linear_est
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.grad_step
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.linear_zero
