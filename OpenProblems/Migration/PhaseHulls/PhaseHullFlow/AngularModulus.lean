import PhaseHullFlow.GaussianPairing

/-! # The comparison bound at the prescribed spatial scales -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 512

namespace MigrationGeometry.PhaseHulls

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}

variable {δ α Λ γ ν T R : ℝ} {p m F A Z Q B J : ℝ → ℝ}
namespace Angular

def gaussNorm (R γ ν T : ℝ) := T^(1/4-ν)*(π/γ)^(1/4:ℝ)*√(ceiling R (γ/T))

theorem gaussNorm_pos (j : 0<R) (l : 0<γ) (s : 0<T) (ν : ℝ) :
    0<gaussNorm R γ ν T := by unfold gaussNorm ceiling;positivity

theorem sheet_sq (p : 0<P) (m : c∈Icc 0 P) (l : 0<γ) (k : 0<t) (ν : ℝ) (n : ℕ) :
    normSq P (sheet P γ ν t c n) ≤ (t^(-ν))^2*ceiling P (γ/t)*√(π/(γ/t)) := by
  have v := (sheets P γ ν t c n).weight.continuousOn
  have a := v.intervalIntegrable (μ:=volume)
  have b : (∫ x in 0..P,sheet P γ ν t c n x) ≤ t^(-ν)*√(π/(γ/t)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (ims_bell_mass p (div_pos l k) c n)
      (show 0≤t^(-ν) by positivity))
    rw [←intervalIntegral.integral_const_mul]
    apply le_of_eq
    exact intervalIntegral.integral_congr fun x _ => ims_linear (fun _ =>
      factor (γ:=γ) (ν:=ν) k) P n (x-c)
  have w : 0≤bellCap P γ ν t := by unfold bellCap ceiling;positivity
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left b w).trans_eq ?_)
  · rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on p.le (v.pow 2).intervalIntegrable (a.const_mul _)
    intro x i
    rw [sq]
    exact mul_le_mul_of_nonneg_right (sheet_bound p i m l k ν n) ((sheets P γ ν t c n).pos x i)
  · unfold bellCap;ring
end Angular

end

/-! ## Scaling at the exponent one quarter -/

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}

variable {δ α Λ γ ν T R : ℝ} {p m F A Z Q B J : ℝ → ℝ}
namespace Angular

theorem norm_factor (l : 0<γ) (k : 0<t) (ν : ℝ) :
    (t^(-ν))^2*√(π/(γ/t))=(t^(1/4-ν)*(π/γ)^(1/4:ℝ))^2 := by
  rw [show π/(γ/t)=t*(π/γ) by field_simp,Real.sqrt_mul k.le,Real.sqrt_eq_rpow,
    Real.sqrt_eq_rpow,mul_pow,←rpow_mul_natCast k.le,
    ←rpow_mul_natCast k.le,←rpow_mul_natCast (div_pos pi_pos l).le,←mul_assoc,
    ←rpow_add k]
  norm_num
  ring_nf
  exact Or.inl trivial

theorem sheet_norm (r₀ : Rates α Λ γ ν) (j : 0<R) (z : R≤P) (m : c∈Icc 0 P)
    (k : 0<t) (e : t≤T) (n : ℕ) :
    normSq P (sheet P γ ν t c n) ≤ gaussNorm R γ ν T ^ 2 := by
  have p := j.trans_le z
  have u := k.trans_le e
  have l := r₀.pos
  have y : ceiling P (γ/t) ≤ ceiling R (γ/T) := by
    unfold ceiling
    gcongr
  refine (sheet_sq p m l k ν n).trans ?_
  rw [mul_right_comm,norm_factor l k,gaussNorm,mul_pow _ (√_),sq_sqrt
    (by unfold ceiling;positivity)]
  have d := sub_nonneg.mpr r₀.last
  gcongr
  unfold ceiling;positivity
end Angular

end

/-! ## The initial Gaussian estimate for an angle in H¹ -/

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}

variable {δ α Λ γ ν T R : ℝ} {p m F A Z Q B J : ℝ → ℝ}
namespace Angular

theorem mixed (p : 0<P) (j : 0<a) (l : 0<b)
    (w : ContinuousOn B (uIcc 0 P)) (v : AC2 P f)
    (k : normSq P B ≤ a^2) (m : slopeCost P f ≤ b^2) :
    weighted P B f ≤ a*b := by
  have r : IntervalIntegrable (fun x => B x^2) volume 0 P := (w.pow 2).intervalIntegrable (μ:=volume)
  have u := v.1.intervalIntegrable_deriv.abs.continuousOn_mul w
  have h : 2*a*b*weighted P B f ≤ b^2*normSq P B+a^2*slopeCost P f := by
    unfold weighted slopeCost normSq
    rw [←intervalIntegral.integral_const_mul,←intervalIntegral.integral_const_mul,
      ←intervalIntegral.integral_const_mul,←intervalIntegral.integral_add (r.const_mul _)
        (v.2.const_mul _)]
    apply intervalIntegral.integral_mono_on p.le (u.const_mul _)
      ((r.const_mul _).add (v.2.const_mul _))
    intro x _
    have t := sq_nonneg (b*B x-a*|deriv f x|)
    rw [sub_sq,mul_pow,mul_pow,sq_abs] at t
    linarith only [t]
  apply le_of_mul_le_mul_left _ (show 0<2*a*b by positivity)
  linarith only [h,mul_le_mul_of_nonneg_left k (sq_nonneg b),
    mul_le_mul_of_nonneg_left m (sq_nonneg a)]

theorem initial (r₀ : Rates α Λ γ ν) (j : 0<R) (z : R≤P) (k : 0<t) (e : t≤T)
    (m : c∈Icc 0 P) (s : AC2 P f) (l : 0<h) (y : slopeCost P f ≤ h^2) :
    probe P γ ν t c f ≤ gaussNorm R γ ν T*h := by
  have p := j.trans_le z
  apply le_of_tendsto (paired p s m r₀.pos k ν)
  exact Eventually.of_forall fun n => mixed p (gaussNorm_pos j r₀.pos (k.trans_le e) ν)
    l (sheets P γ ν t c n).weight.continuousOn s (sheet_norm r₀ j z m k e n) y
end Angular

end

/-! ## Local angle oscillation from a single center -/

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}

variable {δ α Λ γ ν T R : ℝ} {p m F A Z Q B J : ℝ → ℝ}
namespace Angular

theorem central (z : 0<h) (l : 0<γ) (i : |x|≤h) (ν : ℝ) :
    1≤exp γ*h^(2*ν)*weight γ ν (h^2) x := by
  have j : x^2≤h^2 := by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) i 2
  have r : γ*x^2/h^2≤γ := (div_le_iff₀ (by positivity)).mpr
    (mul_le_mul_of_nonneg_left j l.le)
  rw [weight,Real.rpow_def_of_pos z,←exp_add,←exp_add,Real.log_pow]
  rw [Real.one_le_exp_iff]
  push_cast
  linarith only [r]

theorem local_read (p : 0<P) (i : x∈Icc 0 P) (j : y∈Icc 0 P) (l : 0<γ)
    (v : AC2 P f) (z : 0<h) (k : x≤y) (d : y-x≤2*h) (ν : ℝ) :
    |f y-f x| ≤ exp γ*h^(2*ν)*probe P γ ν (h^2) ((x+y)/2) f := by
  let c := (x+y)/2
  have u : c∈Icc 0 P := by constructor <;> dsimp [c] <;> linarith only [i.1,i.2,j.1,j.2]
  have w : uIcc x y ⊆ uIcc 0 P := by
    rw [uIcc_of_le k,uIcc_of_le p.le]
    exact Icc_subset_Icc i.1 j.2
  have a := sheet_int v γ ν (h^2) c 0
  have b := a.mono_set' (show uIoc x y ⊆ uIoc 0 P by
    rw [uIoc_of_le k,uIoc_of_le p.le];exact Ioc_subset_Ioc i.1 j.2)
  have r := (increasing p v γ ν (h^2) c).ge_of_tendsto (paired p v u l (by positivity) ν) 0
  refine le_trans ?_ (mul_le_mul_of_nonneg_left r (by positivity))
  unfold weighted
  have s := intervalIntegral.integral_mono_interval i.1 k j.2
    (show 0 ≤ᵐ[volume.restrict (Ioc 0 P)] (fun t => sheet P γ ν (h^2) c 0 t*|deriv f t|) from
      Eventually.of_forall (fun t => mul_nonneg (exp_pos _).le (abs_nonneg (deriv f t)))) a
  refine le_trans ?_ (mul_le_mul_of_nonneg_left s (by positivity))
  rw [←(v.1.mono w).integral_deriv_eq_sub,←intervalIntegral.integral_const_mul]
  refine (intervalIntegral.abs_integral_le_integral_abs k).trans
    (intervalIntegral.integral_mono_on k (v.1.mono w).intervalIntegrable_deriv.abs
      (b.const_mul _) ?_)
  intro t r
  have L : |t-c|≤h := by rw [abs_le];unfold c;constructor <;> linarith only [r.1,r.2,d]
  rw [←mul_assoc]
  exact le_mul_of_one_le_left (abs_nonneg _) (central z l L ν)
end Angular

end

/-! ## A bound preserved by arbitrarily fine angular steps -/

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}

variable {δ α Λ γ ν T R : ℝ} {p m F A Z Q B J : ℝ → ℝ}
namespace Angular

structure Envelope (P γ ν b s C K ε t : ℝ) (f : ℝ → ℝ) : Prop where
  data : AC2 P f
  total : variation P f ≤ K
  control : ∀ u∈Icc b (1+t),∀ c∈Icc 0 P,probe P γ ν u c f ≤ C+ε*(s-t)

theorem envelope_zero (r₀ : Rates α Λ γ ν) (j : 0<R) (z : R≤P) (p : 0<b)
    (e : s≤T) (a : AC2 P f) (l : 0<h) (y : slopeCost P f ≤ h^2) (ε : ℝ) :
    Envelope P γ ν b s (gaussNorm R γ ν (1+T)*h) (variation P f) ε s f := by
  refine ⟨a,le_rfl,fun u w c i => ?_⟩
  rw [sub_self,mul_zero,add_zero]
  exact initial r₀ j z (p.trans_le w.1) (w.2.trans (by linarith only [e])) i a l y

def stepMax (P γ ν b T K ε : ℝ) := ε/(1+errBound P γ ν b (1+T)*K)

theorem err_pos (p : 0<P) (l : 0<γ) (a : 0<b) (j : 0<T) (ν : ℝ) :
    0<errBound P γ ν b (1+T) := by unfold errBound ddCap ceiling;positivity

theorem stepMax_pos (p : 0<P) (l : 0<γ) (a : 0<b) (j : 0<T)
    (k : 0≤K) (v : 0<ε) (ν : ℝ) :
    0<stepMax P γ ν b T K ε := by
  have r := err_pos p l a j ν
  unfold stepMax;positivity

theorem Envelope.next (h : Envelope P γ ν b s C K ε t f)
    (r₀ : Rates α Λ γ ν) (med : Medium P α Λ A) (j : Step P (t-u) A f g q)
    (p : 0<b) (z : 0<T) (m : t≤T) (k : t-u≤stepMax P γ ν b T K ε) :
    Envelope P γ ν b s C K ε u g := by
  have v := (decreasing med j).trans h.total
  have a := j.time
  have l := err_pos med.per r₀.pos p z ν
  have y := (variation_nonneg med.per g).trans v
  have r := (le_div_iff₀ (by positivity : 0<1+errBound P γ ν b (1+T)*K)).mp k
  refine ⟨j.new,v,fun d w c i => ?_⟩
  have d₁ : d+(t-u)≤1+t := by linarith only [w.2]
  refine (propagation r₀ med j p w.1 (d₁.trans (add_le_add_right m 1)) i).trans ?_
  have d₂ := h.control _ ⟨by linarith only [w.1,a],d₁⟩ _ i
  linarith only [d₂, mul_le_mul_of_nonneg_left v
    (show 0≤(t-u)^2*errBound P γ ν b (1+T) by positivity),
    mul_le_mul_of_nonneg_left r a.le,sq_nonneg (t-u)]
end Angular

end

/-! ## Recovering the spatial modulus at any allowed scale -/

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}

variable {δ α Λ γ ν T R : ℝ} {p m F A Z Q B J : ℝ → ℝ}
namespace Angular

def Osc (P h L : ℝ) (f : ℝ → ℝ) := ∀ x∈Icc (0:ℝ) P,∀ y∈Icc (0:ℝ) P,
    |x-y|≤2*h → |f x-f y|≤L

theorem Envelope.osc (u : Envelope P γ ν b s C K ε t f)
    (p : 0<P) (g₀ : 0<γ) (e : 0<h) (k : h≤1) (v : b≤h^2) (r : 0≤t)
    (m : s≤T) (j : 0<ε) :
    Osc P h (exp γ*h^(2*ν)*(C+ε*T)) f := by
  have w : h^2∈Icc b (1+t) := ⟨v,by nlinarith only [r,k,e]⟩
  have a (x) (i : x∈Icc 0 P) (y) (l : y∈Icc 0 P) (d : y-x≤2*h) (z : x≤y) :
      |f y-f x|≤exp γ*h^(2*ν)*(C+ε*T) := by
    refine (local_read p i l g₀ u.data e z d ν).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have b₀ : (x+y)/2∈Icc 0 P := by constructor <;> linarith only [i.1,i.2,l.1,l.2]
    exact (u.control _ w _ b₀).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (by linarith only [m,r]) j.le))
  intro x i y l d
  rcases le_total y x with z|z
  · exact a y l x i ((le_abs_self _).trans d) z
  rw [abs_sub_comm] at d ⊢
  exact a x i y l ((le_abs_self _).trans d) z

def reach (R J ν : ℝ) := min (min (1/2) (R/8)) (J^(-(1/(2*ν))))

theorem reach_bounds (p : 0<R) (l : 0<L) (u : 0<ν) :
    0<reach R L ν ∧ reach R L ν≤1/2 ∧ reach R L ν≤R/8 ∧
    (reach R L ν)^(2*ν)*L≤1 := by
  have z : 0<reach R L ν := by unfold reach;positivity
  refine ⟨z,(min_le_left _ _).trans (min_le_left _ _),
    (min_le_left _ _).trans (min_le_right _ _),?_⟩
  apply le_trans (mul_le_mul_of_nonneg_right
    (rpow_le_rpow z.le (min_le_right _ _) (by positivity)) l.le)
  rw [←rpow_mul l.le,show -(1/(2*ν))*(2*ν)=-1 by field_simp,Real.rpow_neg_one,
    inv_mul_cancel₀ l.ne']
end Angular

end

end MigrationGeometry.PhaseHulls

#print axioms MigrationGeometry.PhaseHulls.Angular.sheet_sq
#print axioms MigrationGeometry.PhaseHulls.Angular.sheet_norm
#print axioms MigrationGeometry.PhaseHulls.Angular.initial
#print axioms MigrationGeometry.PhaseHulls.Angular.local_read
#print axioms MigrationGeometry.PhaseHulls.Angular.envelope_zero
#print axioms MigrationGeometry.PhaseHulls.Angular.Envelope.next
#print axioms MigrationGeometry.PhaseHulls.Angular.stepMax_pos
#print axioms MigrationGeometry.PhaseHulls.Angular.Envelope.osc
#print axioms MigrationGeometry.PhaseHulls.Angular.reach_bounds
