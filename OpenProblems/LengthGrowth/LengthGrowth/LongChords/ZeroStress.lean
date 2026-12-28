import LengthGrowth.LongChords.ZeroCompactness

/-! # Stress compactness at bounded loss -/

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

theorem arc_le_total {f : ℝ → ℝ} (i : Continuous f) (j : Periodic f) (e : ∀ t,0≤f t)
    (l : y∈Icc x (x+1)) : (∫ t in x..y,f t)≤total f := by
  have r := intervalIntegral.integral_mono_interval (le_refl x) l.1 l.2
    (Eventually.of_forall e) (i.intervalIntegrable x (x+1) (μ:=volume))
  rw [j.intervalIntegral_add_eq _ 0,zero_add] at r
  exact r

theorem arc_square {f g l : ℝ → ℝ} (i : x≤y)
    (a : Continuous f) (b : Continuous g) (c : Continuous l)
    (d : ∀ t,0≤g t) (e : ∀ t,0≤l t)
    (m : ∀ t,f t^2≤g t*l t) (h : 0<C) (w : (∫ t in x..y,g t)≤C) :
    (∫ t in x..y,f t)^2≤C*(∫ t in x..y,l t) := by
  let A := ∫ t in x..y,f t
  have n := intervalIntegral.integral_mono_on i
    ((show Continuous (fun y => 2*A*C*f y) by fun_prop).intervalIntegrable _ _ (μ:=volume))
    ((show Continuous (fun y => A^2*g y+C^2*l y) by fun_prop).intervalIntegrable _ _)
    (fun t _ => weighted_young (d t) (e t) (m t) A C)
  rw [intervalIntegral.integral_add ((b.intervalIntegrable _ _).const_mul _)
    ((c.intervalIntegrable _ _).const_mul _),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at n
  apply le_of_mul_le_mul_left _ h
  unfold A at n
  linarith only [n,mul_le_mul_of_nonneg_left w (sq_nonneg A)]

namespace Axis
variable (w : Axis K ε m)

def σ (x : ℝ) := w.g x*w.square x
def loss (x : ℝ) := w.g x*w.f x^2
theorem loss_nn (x) : 0≤w.loss x := mul_nonneg (w.pg' x).le (sq_nonneg _)
theorem loss_per : Periodic w.loss := fun x => by simp only [loss,w.pg x,w.pf x]
theorem loss_arc (i : y∈Icc x (x+1)) : (∫ t in x..y,w.loss t)≤w.cost :=
  arc_le_total w.continuous_cost w.loss_per w.loss_nn i
theorem length_arc (i : y∈Icc x (x+1)) : (∫ t in x..y,w.g t)≤K :=
  (arc_le_total w.cg w.pg (fun _ => (w.pg' _).le) i).trans w.length

theorem e_nn (x) : 0≤w.energy x := by unfold energy bend;positivity
theorem s_nn (x) : 0≤w.square x := by unfold square stress2;positivity
theorem cσ : Continuous w.σ := w.cg.mul w.cs
theorem σ_nn (x) : 0≤w.σ x := mul_nonneg (w.pg' x).le (w.s_nn x)

theorem ge (x) : w.g x*w.energy x≤K := by
  have k := w.density x
  unfold energy
  linarith only [k,w.upper,mul_nonneg (w.pg' x).le (sq_nonneg ε)]

theorem du_p (x) : HasDerivAt (fun t => ε*(w.u t*w.p t))
    (w.σ x-3*w.g x*w.energy x^2+ε*w.g x*w.u x*w.f x) x := by
  convert! ((w.du x).mul (w.dp x)).const_mul ε using 1
  unfold σ square stress2 energy bend
  have := w.scale
  field_simp
  ring
end Axis

end

/-! ## A local upper bound for the squared stress in arclength -/

section
open LengthGrowth ActualFlow ActualFlow.ForwardImmersion
open Evolution Evolution.Sequence Label Label.Geometry Frenet

variable {P ξ K M R ε c d t s m a b u v x y h k C T A D r z : ℝ} {p : Flow T K M}

namespace Axis
variable (w : Axis K ε m)

def work (x : ℝ) := w.σ x-3*w.g x*w.energy x^2+ε*w.g x*w.u x*w.f x

theorem work_estimate (x) :
    w.σ x≤w.work x+3*K^2+ε*K*(w.g x+w.loss x) := by
  have k := w.nonneg
  have i := w.scale
  have j := w.pg' x
  have a := mul_le_mul (w.ge x) (w.boundE x) (w.e_nn x) k
  have b : |w.u x*w.f x|≤K*(1+w.f x^2) := by
    rw [abs_mul]
    exact mul_le_mul (w.boundU x) (by
      linarith only [sq_nonneg (|w.f x|-1),sq_abs (w.f x),sq_nonneg (w.f x)])
      (abs_nonneg _) k
  unfold work loss energy at *
  linarith only [a,mul_le_mul_of_nonneg_left (abs_le.mp b).1 (mul_nonneg i.le j.le)]

theorem virial (i : y∈Icc x (x+1)) :
    (∫ u in x..y,w.σ u)≤3*K^2*(y-x)+ε*(3*K^2+K*w.cost) := by
  have k := w.nonneg
  have p := w.scale
  have d (t) : |w.u t*w.p t|≤K^2 := by
    rw [abs_mul,pow_two]
    exact mul_le_mul (w.boundU t) (w.boundP t) (abs_nonneg _) k
  have c : Continuous w.work :=
    (w.cσ.sub ((continuous_const.mul w.cg).mul (w.ce.pow 2))).add
      (((continuous_const.mul w.cg).mul w.cu).mul w.df.continuous)
  have u := c.intervalIntegrable x y (μ:=volume)
  have l := w.cg.intervalIntegrable x y (μ:=volume)
  have a : IntervalIntegrable w.loss volume x y := w.continuous_cost.intervalIntegrable _ _
  have e := intervalIntegral.integral_mono_on i.1
    (w.cσ.intervalIntegrable x y (μ:=volume))
    ((u.add (intervalIntegrable_const (c:=3*K^2))).add ((l.add a).const_mul (ε*K)))
    (fun t _ => w.work_estimate t)
  rw [intervalIntegral.integral_add (u.add intervalIntegrable_const) ((l.add a).const_mul _),
    intervalIntegral.integral_add u intervalIntegrable_const,intervalIntegral.integral_const,
    smul_eq_mul,intervalIntegral.integral_const_mul,intervalIntegral.integral_add l a,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f':=w.work) (fun t _ => w.du_p t) u] at e
  linarith only [e,mul_le_mul_of_nonneg_left
    (add_le_add (w.length_arc i) (w.loss_arc i)) (mul_nonneg p.le k),
    mul_le_mul_of_nonneg_left (abs_le.mp (d y)).2 p.le,
    mul_le_mul_of_nonneg_left (abs_le.mp (d x)).1 p.le]
end Axis

end

/-! ## The signed square controls oscillation across zero -/

section
open LengthGrowth ActualFlow ActualFlow.ForwardImmersion
open Evolution Evolution.Sequence Label Label.Geometry Frenet

variable {P ξ K M R ε c d t s m a b u v x y h k C T A D r z : ℝ} {p : Flow T K M}

def signedSq (x : ℝ) := Mass.clip x-Mass.clip (-x)

theorem signedDer (x) : HasDerivAt signedSq (2*|x|) x := by
  convert! (Mass.clip_slope x).sub ((Mass.clip_slope (-x)).comp x (hasDerivAt_id' x).neg) using 1
  rcases le_total x 0 with l|l
  · rw [max_eq_right l,max_eq_left (neg_nonneg.mpr l),abs_of_nonpos l];ring
  · rw [max_eq_left l,max_eq_right (neg_nonpos.mpr l),abs_of_nonneg l];ring

theorem signedControl (u v : ℝ) : (v-u)^2≤2*|signedSq v-signedSq u| := by
  wlog h : u≤v generalizing u v
  · rw [abs_sub_comm,sub_sq_comm]
    exact this _ _ (le_of_not_ge h)
  apply le_trans _ (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num : (0:ℝ)≤2))
  unfold signedSq Mass.clip
  rcases le_total u 0 with i|i
  · rw [max_eq_right i,max_eq_left (neg_nonneg.mpr i)]
    rcases le_total v 0 with j|j
    · rw [max_eq_right j,max_eq_left (neg_nonneg.mpr j)]
      nlinarith only [mul_nonneg (sub_nonneg.mpr h) (neg_nonneg.mpr j),sq_nonneg (v-u)]
    · rw [max_eq_left j,max_eq_right (neg_nonpos.mpr j)]
      nlinarith only [sq_nonneg (v+u)]
  · have j := i.trans h
    rw [max_eq_left i,max_eq_right (neg_nonpos.mpr i),max_eq_left j,max_eq_right (neg_nonpos.mpr j)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr h) i,sq_nonneg (v-u)]

namespace Axis
variable (w : Axis K ε m)

theorem craw : Continuous w.raw := (w.ce.mul w.ct).add (w.cp.mul w.cn)
theorem pRaw : Periodic w.raw := by
  have lp : Periodic w.p := by
    intro x
    have e : deriv w.u (x+1)=deriv w.u x := by
      simpa only [show (fun y => w.u (y+1))=w.u from funext w.pu] using
        (deriv_comp_add_const (f:=w.u) 1 x).symm
    rw [(w.du _).deriv,(w.du _).deriv,w.pg x] at e
    exact mul_left_cancel₀ (w.pg' x).ne' ((div_left_inj' w.scale.ne').mp e)
  exact fun x => by simp only [raw,energy,bend,w.pu x,w.pt x,lp x,w.pn x]

theorem raw_le (x) : w.raw x^2≤2*w.square x := by
  have z : ∀ a b : ℝ,|b|≤1 → (a*b)^2≤a^2 := by
    intro a b h
    rw [mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _) (by nlinarith [sq_abs b,abs_nonneg b])
  change (w.energy x*w.T x+w.p x*w.N x)^2≤2*(w.energy x^2+w.p x^2)
  linarith only [sq_nonneg (w.energy x*w.T x-w.p x*w.N x),
    z (w.energy x) _ (w.boundT x),z (w.p x) _ (w.boundN x)]

def slope (x : ℝ) := 2*|w.raw x| *(w.g x*w.f x*w.N x)
theorem cslope : Continuous w.slope :=
  (continuous_const.mul w.craw.abs).mul ((w.cg.mul w.df.continuous).mul w.cn)
theorem slope_le (x) : w.slope x^2≤8*w.σ x*w.loss x := by
  have n : w.N x^2≤1 := by nlinarith [w.boundN x,sq_abs (w.N x),abs_nonneg (w.N x)]
  unfold slope σ loss
  rw [mul_pow,mul_pow,sq_abs,mul_pow]
  have e := mul_le_of_le_one_right (sq_nonneg (w.g x*w.f x)) n
  linarith only [mul_le_mul (w.raw_le x) e (by positivity)
      (mul_nonneg (by norm_num : (0:ℝ)≤2) (w.s_nn x))]
end Axis

end

/-! ## Uniform spatial control of the stress at bounded loss -/

section
open LengthGrowth ActualFlow ActualFlow.ForwardImmersion
open Evolution Evolution.Sequence Label Label.Geometry Frenet

variable {P ξ K M R ε c d t s m a b u v x y h k C T A D r z : ℝ} {p : Flow T K M}

def modCost (K D : ℝ) := 32*(D+1)*(3*K^2+K*D)

namespace Axis
variable (w : Axis K ε m)

theorem modulus (i : y∈Icc x (x+1)) (d : w.cost≤D) :
    (w.raw y-w.raw x)^4≤modCost K D*((y-x)+ε) := by
  have k := w.nonneg
  have p := w.scale
  have l := w.cost_nonneg.trans d
  have j := arc_square (l:=fun z => 8*w.σ z) (g:=w.loss) i.1 w.cslope w.continuous_cost
    (continuous_const.mul w.cσ) w.loss_nn
    (fun z => mul_nonneg (by norm_num) (w.σ_nn z))
    (fun z => by rw [mul_comm (w.loss z)];exact w.slope_le z)
    (by positivity : 0<D+1) ((w.loss_arc i).trans (by linarith only [d]))
  have a (z) : HasDerivAt (fun z => signedSq (w.raw z)) (w.slope z) z :=
    (signedDer (w.raw z)).comp z (w.dw z)
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => a u) (w.cslope.intervalIntegrable _ _)] at j
  have r := pow_le_pow_left₀ (sq_nonneg _) (signedControl (w.raw x) (w.raw y)) 2
  rw [mul_pow,sq_abs] at r
  have b : (∫ u in x..y,w.σ u)≤(3*K^2+K*D)*(y-x+ε) := by
    linarith only [w.virial i,mul_nonneg (mul_nonneg k l) (sub_nonneg.mpr i.1),
      mul_le_mul_of_nonneg_left d (mul_nonneg p.le k)]
  unfold modCost
  linarith only [j,r,mul_le_mul_of_nonneg_left b (by positivity : 0≤D+1)]
end Axis

theorem raw_compact {W₀ : ℕ → ℝ → ℝ} {ρ : ℕ → ℝ}
    (small : Tendsto ρ atTop (𝓝 0))
    (e : ∀ n,∃ m,∃ w : Axis K (ρ n) m,W₀ n=w.raw ∧ w.cost≤D) :
    ∃ j : ℕ → ℕ,StrictMono j ∧ ∃ f,ContinuousOn f unitSeg ∧
      TendstoUniformlyOn (W₀ ∘ j) f atTop unitSeg := by
  choose m w u d using e
  have z : 0<K := zero_lt_one.trans_le (w 0).large
  have l := (w 0).cost_nonneg.trans (d 0)
  have a : 0<modCost K D := by unfold modCost;positivity
  refine Compactness.subsequence isCompact_Icc (C:=2*K)
    (fun n x _ => by rw [u n];exact (w n).raw_cap x)
    (fun n => by rw [u n];exact (w n).craw.continuousOn) ?_
  intro r h
  let δ := r^4/(2*modCost K D)
  have p : 0<δ := by unfold δ;positivity
  refine ⟨δ,p,?_⟩
  filter_upwards [small.eventually (gt_mem_nhds p)] with n g
  intro x b y k v
  rw [u n,Real.dist_eq]
  apply lt_of_pow_lt_pow_left₀ 4 h.le
  rw [show |(w n).raw x-(w n).raw y|^4=((w n).raw x-(w n).raw y)^4 by
    rw [show 4=2*2 by decide,pow_mul,sq_abs,pow_mul]]
  have t : modCost K D*(dist x y+ρ n)<r^4 := by
    calc
      _ < modCost K D*(δ+δ) := mul_lt_mul_of_pos_left (add_lt_add v g) a
      _ = _ := by unfold δ;field_simp;ring
  rw [Real.dist_eq] at t
  rcases le_total y x with q|q
  · rw [abs_of_nonneg (sub_nonneg.mpr q)] at t
    exact ((w n).modulus ⟨q,by linarith only [b.2,k.1]⟩ (d n)).trans_lt t
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr q)] at t
    rw [←Even.neg_pow (by decide : Even 4),neg_sub]
    exact ((w n).modulus ⟨q,by linarith only [k.2,b.1]⟩ (d n)).trans_lt t

end

end LengthGrowth.LongChords.Recovery.Material.Zero

#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Axis.du_p
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.arc_square
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Axis.virial
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.signedControl
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Axis.slope_le
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Axis.modulus
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.raw_compact
