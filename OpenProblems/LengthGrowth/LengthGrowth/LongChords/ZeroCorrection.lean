import LengthGrowth.LongChords.ZeroStress

/-! # The local tangent identity on a positive arc -/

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

namespace Axis
variable (w : Axis K ε m)
theorem dL (x) (p : 0<w.square x) : HasDerivAt w.rotated (w.g x*w.f x*w.rightFactor x) x := by
  convert! (w.dj x).div (w.dS x) (p).ne' using 1
  unfold rightFactor rotated
  have e := p
  field_simp

theorem dB (x) (p : 0<w.square x) : HasDerivAt w.corrector
    (-(w.g x*w.p x/ε)*w.rotated x+(-w.u x)*(w.g x*w.f x*w.rightFactor x)) x :=
  (w.du x).neg.mul (w.dL x p)

theorem decomposition (x) (p : 0<w.square x) : w.energy x*w.inverse x-w.p x*w.rotated x=w.T x := by
  have h := p
  unfold inverse rotated
  field_simp
  change _=_*(w.energy x^2+w.p x^2)
  ring

theorem exact_tangent (x) (p : 0<w.square x) : w.tangent x=w.stress x+ε*deriv w.corrector x+w.residual x := by
  have k := congrArg (fun r => r*w.inverse x) (w.density x)
  have l := congrArg (fun r => w.g x*r) (w.decomposition x p)
  have z := w.scale
  rw [(w.dB x p).deriv]
  unfold tangent stress residual
  rw [show ε*(-(w.g x*w.p x/ε)*w.rotated x+-w.u x*(w.g x*w.f x*w.rightFactor x))=
    -w.g x*w.p x*w.rotated x-ε*w.u x*(w.g x*w.f x*w.rightFactor x) by field_simp;ring]
  unfold energy at *
  linarith only [k,l]

theorem inv_bound (p : 0<w.square x) (k : 1/w.square x≤C) (b : K≤C) :
    |w.inverse x|≤jBound C ∧ |w.rotated x|≤jBound C ∧ |w.rightFactor x|≤dBound C := by
  have i := w.nonneg.trans b
  have l : |w.rotated x|≤jBound C := by
    rw [rotated,sub_eq_add_neg,←neg_mul]
    exact j_bound i ((w.ebd x).trans b) (by rw [abs_neg];exact (w.boundP x).trans b)
      (w.boundN x) (w.boundT x) p k
  exact ⟨j_bound i ((w.ebd x).trans b) ((w.boundP x).trans b) (w.boundT x) (w.boundN x) p k,l,
    d_bound i (by rw [abs_neg];exact w.boundT x) ((w.boundP x).trans b) l p k⟩

theorem cor_bound (p : 0<w.square x) (k : 1/w.square x≤C) (b : K≤C) :
    |w.corrector x|≤C*jBound C ∧ |w.residual x|≤ε*gain C*(2*w.g x+w.loss x) := by
  obtain ⟨a,l,h⟩ := w.inv_bound p k b
  have i := w.nonneg.trans b
  have r := (j0 i).trans (gains i).2.1
  constructor
  · rw [corrector,abs_mul,abs_neg]
    exact mul_le_mul ((w.boundU x).trans b) l (abs_nonneg _) i
  rw [residual,abs_mul,abs_mul,abs_of_pos w.scale,abs_of_pos (w.pg' x),mul_assoc,
    show ε*gain C*(2*w.g x+w.loss x)=ε*(w.g x*(gain C*(|w.f x|+ε)))+
      ε*w.g x*gain C*(2+w.f x^2-(|w.f x|+ε)) by unfold loss;ring]
  apply le_add_of_le_of_nonneg _ (mul_nonneg
    (mul_nonneg (mul_nonneg w.scale.le (w.pg' x).le) r) (by
      linarith only [w.small,sq_nonneg (|w.f x|-1),sq_abs (w.f x),sq_nonneg (w.f x)]))
  apply mul_le_mul_of_nonneg_left _ w.scale.le
  apply mul_le_mul_of_nonneg_left _ (w.pg' x).le
  apply (abs_sub _ _).trans
  rw [mul_add,abs_mul,abs_mul,abs_mul,abs_of_pos w.scale,
    mul_right_comm |w.u x|,mul_comm ε]
  exact add_le_add (mul_le_mul_of_nonneg_right ((mul_le_mul ((w.boundU x).trans b) h
    (abs_nonneg _) i).trans (gains i).1) (abs_nonneg _))
    (mul_le_mul_of_nonneg_right (a.trans (gains i).2.1) w.scale.le)
end Axis

end

/-! ## An increment estimate with a prescribed local slope -/

section
open LengthGrowth ActualFlow ActualFlow.ForwardImmersion
open Evolution Evolution.Sequence Label Label.Geometry Frenet

variable {P ξ K M R ε c d t s m a b u v x y h k C T A D r z : ℝ} {p : Flow T K M}
variable {f g l q u₁ v₁ X₁ X₂ : ℝ → ℝ}

theorem by_primitive (i : x≤y) (c : Continuous g)
    (d : ∀ t∈Icc x y,HasDerivAt f (l t) t)
    (w : ∀ t∈Icc x y,|l t|≤g t) :
    |f y-f x|≤∫ t in x..y,g t := by
  have s : ContinuousOn f (Icc x y) := fun t j => (d _ j).continuousAt.continuousWithinAt
  have u := (prim_cont c).continuousOn (s:=Icc x y)
  have a := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc x y)
    (f':=fun t => g t-l t) (u.sub s)
    (fun t j => ((prime c t).sub (d _ (interior_subset j))).hasDerivWithinAt)
    (fun t j => sub_nonneg.mpr (abs_le.mp (w _ (interior_subset j))).2)
  have b := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc x y)
    (f':=fun t => g t+l t) (u.add s)
    (fun t j => ((prime c t).add (d _ (interior_subset j))).hasDerivWithinAt)
    (fun t j => by linarith only [(abs_le.mp (w t (interior_subset j))).1])
  have r := a (left_mem_Icc.mpr i) (right_mem_Icc.mpr i) i
  have z := b (left_mem_Icc.mpr i) (right_mem_Icc.mpr i) i
  simp only [Pi.add_apply,Pi.sub_apply] at r z
  rw [←prim_inc c,abs_le]
  constructor <;> linarith only [r,z]

def incCost (C D : ℝ) := gain C*(2*C+D)+2*C*jBound C

namespace Axis
variable (w : Axis K ε m)

theorem local_increment (i : y∈Icc x (x+1)) (c : K≤C) (d : w.cost≤D)
    (h₀ : ∀ t∈Icc x y,0<w.square t ∧ 1/w.square t≤C ∧ |w.stress t-z|≤r) :
    |w.X y-w.X x-z*(y-x)|≤r*(y-x)+ε*incCost C D := by
  let f (t) := w.X t-ε*w.corrector t-z*t
  let l (t) := w.stress t-z+w.residual t
  let g (t) := r+ε*gain C*(2*w.g t+w.loss t)
  have u : Continuous g := continuous_const.add
    (continuous_const.mul ((continuous_const.mul w.cg).add w.continuous_cost))
  have v (t) (j : t∈Icc x y) : HasDerivAt f (l t) t := by
    have a := (h₀ t j).1
    have b := ((w.dB t a).differentiableAt).hasDerivAt
    convert! ((w.dx t).sub (b.const_mul ε)).sub ((hasDerivAt_id' t).const_mul z) using 1
    unfold l
    have e := w.exact_tangent t a
    unfold tangent at e
    linarith only [e]
  have a := by_primitive i.1 u v (fun t j => (abs_add_le _ _).trans (add_le_add
    (h₀ t j).2.2 (w.cor_bound (h₀ t j).1 (h₀ t j).2.1 c).2))
  have s := (w.cg.intervalIntegrable x y (μ:=volume)).const_mul (2:ℝ)
  have b : IntervalIntegrable w.loss volume x y := w.continuous_cost.intervalIntegrable _ _
  unfold g f at a
  rw [intervalIntegral.integral_add intervalIntegrable_const ((s.add b).const_mul _),
    intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add s b,intervalIntegral.integral_const_mul] at a
  have e := w.nonneg.trans c
  have k := mul_nonneg w.scale.le ((j0 e).trans (gains e).2.1)
  have L := mul_le_mul_of_nonneg_left (show 2*(∫ t in x..y,w.g t)+(∫ t in x..y,w.loss t)
      ≤2*C+D by linarith only [w.length_arc i,w.loss_arc i,c,d]) k
  have B t (j : t∈Icc x y) := mul_le_mul_of_nonneg_left
    (w.cor_bound (h₀ t j).1 (h₀ t j).2.1 c).1 w.scale.le
  have P t (j : t∈Icc x y) : |ε*w.corrector t|≤ε*(C*jBound C) := by
    rw [abs_mul,abs_of_pos w.scale];exact B _ j
  rw [abs_le,incCost]
  constructor <;> linarith only [abs_le.mp a,L,abs_le.mp (P _ (left_mem_Icc.mpr i.1)),
    abs_le.mp (P _ (right_mem_Icc.mpr i.1))]
end Axis

end

/-! ## Stress selection on the entire spatial covering line -/

section
open LengthGrowth ActualFlow ActualFlow.ForwardImmersion
open Evolution Evolution.Sequence Label Label.Geometry Frenet

variable {P ξ K M R ε c d t s m a b u v x y h k C T A D r z : ℝ} {p : Flow T K M}

structure Uniform (V : ℕ → ℝ → ℝ) (f : ℝ → ℝ) : Prop where
  ct : Continuous f
  loop : Periodic f
  conv : TendstoUniformly V f atTop

theorem Uniform.sub {V : ℕ → ℝ → ℝ} {f : ℝ → ℝ} (a : Uniform V f)
    {j : ℕ → ℕ} (d : Tendsto j atTop atTop) : Uniform (V ∘ j) f := by
  exact ⟨a.ct,a.loop,Metric.tendstoUniformly_iff.mpr fun e h =>
    d.eventually (Metric.tendstoUniformly_iff.mp a.conv e h)⟩

theorem stress_selection {V : ℕ → ℝ → ℝ} {ρ : ℕ → ℝ}
    (small : Tendsto ρ atTop (𝓝 0))
    (e : ∀ n,∃ m,∃ w : Axis K (ρ n) m,V n=w.raw ∧ w.cost≤D) :
    ∃ j : ℕ → ℕ,StrictMono j ∧ ∃ f,Uniform (V ∘ j) f := by
  obtain ⟨j,k,f,_,a⟩ := raw_compact small e
  have per (n) : Periodic (V (j n)) := by
    obtain ⟨_,w,h,_⟩ := e (j n)
    rw [h]
    exact w.pRaw
  have ct (n) : Continuous (V (j n)) := by
    obtain ⟨_,w,h,_⟩ := e (j n)
    rw [h]
    exact w.craw
  let g (x : ℝ) := f (Int.fract x)
  have t : TendstoUniformly (V ∘ j) g atTop := by
    apply Metric.tendstoUniformly_iff.mpr
    intro r h
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp a r h] with n u x
    have y := u (Int.fract x) ⟨Int.fract_nonneg x,(Int.fract_lt_one x).le⟩
    have p : V (j n) (Int.fract x)=V (j n) x := by
      simpa only [Int.fract,zsmul_eq_mul,mul_one] using (per n).sub_zsmul_eq ⌊x⌋ (x:=x)
    simp only [Function.comp_apply,p] at y
    exact y
  refine ⟨j,k,g,t.continuous (Eventually.of_forall ct).frequently,fun x => ?_,t⟩
  exact tendsto_nhds_unique (t.tendsto_at _) ((t.tendsto_at x).congr'
    (Eventually.of_forall fun n => (per n x).symm))

end

end LengthGrowth.LongChords.Recovery.Material.Zero

#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Axis.exact_tangent
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Axis.cor_bound
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Axis.local_increment
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.stress_selection
