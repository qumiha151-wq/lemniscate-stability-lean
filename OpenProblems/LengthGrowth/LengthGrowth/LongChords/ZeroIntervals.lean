import LengthGrowth.LongChords.ZeroCovariance

/-! # Length and covariance on positive intervals -/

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
open Oscillation Oscillation.Rotor
variable {H : ℝ → ℝ → ℝ} {B : ℝ}
variable {ρ M₀ : ℕ → ℝ} {w : ∀ n,Axis K (ρ n) (M₀ n)}
variable {X₀ X₁ W₀ W₁ S₀ : ℕ → ℝ → ℝ} {f g l v₀ q u₁ : ℝ → ℝ}

open Average
open Function (rightLim)
open Planar
variable {F₀ F₁ F₂ F₃ P₁ P₂ Q₁ Q₂ : ℝ → ℝ}
variable {z₀ : ∀ n,Axis K (ρ n) (M₀ n)}

def shield (a b : ℝ) (n : ℕ) (x : ℝ) :=
  max 0 (1-n*max 0 (max (a-x) (x-b)))

theorem shield_ct (a b n) : Continuous (shield a b n) := by unfold shield;fun_prop
theorem shield_eq (n) (i : x∈Icc a b) : shield a b n x=1 := by
  unfold shield
  rw [max_eq_left (max_le (sub_nonpos.mpr i.1) (sub_nonpos.mpr i.2)),mul_zero,sub_zero,
    max_eq_right zero_le_one]
theorem shield_nn (a b n x) : 0≤shield a b n x := le_max_left _ _
theorem shield_le (a b n x) : shield a b n x≤1 := by
  unfold shield
  exact max_le zero_le_one (sub_le_self _ (mul_nonneg (by positivity) (le_max_left _ _)))

theorem shield_limit (p : Continuous f) (i : a∈unitSeg) (j : b∈unitSeg) (l : a≤b) :
    Tendsto (fun n => pair (shield a b n) f) atTop (𝓝 (∫ x in a..b,f x)) := by
  let H := (Ioc a b).indicator f
  have h : (∫ x,H x ∂sliceVol)=∫ x in a..b,f x := by
    rw [show H=(Ioc a b).indicator f from rfl,integral_indicator measurableSet_Ioc,
      intervalIntegral.integral_of_le l,sliceVol,Measure.restrict_restrict_of_subset
        (Ioc_subset_Ioc i.1 j.2)]
  rw [←h]
  unfold pair
  simp only [intervalIntegral.integral_of_le zero_le_one]
  apply tendsto_integral_of_dominated_convergence (μ:=sliceVol) (fun x => |f x|) _
    (p.abs.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  · intro n
    exact Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (shield_nn a b n x)]
      exact mul_le_of_le_one_left (abs_nonneg _) (shield_le _ _ _ _)
  · filter_upwards [ae_restrict_of_ae
      (show ∀ᵐ x : ℝ,x≠a by rw [ae_iff];simp)] with x e
    apply tendsto_const_nhds.congr'
    by_cases g : x∈Ioc a b
    · exact Eventually.of_forall fun n => by
        change H x = shield a b n x*f x
        rw [show H x=f x from indicator_of_mem g _,shield_eq n (Ioc_subset_Icc_self g),one_mul]
    let y := max 0 (max (a-x) (x-b))
    have d : 0<y := by
      unfold y
      rcases lt_or_gt_of_ne e with r|r
      · exact (sub_pos.mpr r).trans_le ((le_max_left _ _).trans (le_max_right _ _))
      · have k : b<x := lt_of_not_ge fun t => g ⟨r,t⟩
        exact (sub_pos.mpr k).trans_le ((le_max_right _ _).trans (le_max_right _ _))
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1/y))] with n r
    rw [show H x=0 from indicator_of_notMem g _,shield,
      max_eq_left (sub_nonpos.mpr ((div_le_iff₀ d).mp r)),zero_mul]
  · exact fun n => ((shield_ct a b n).mul p).aestronglyMeasurable

end

/-! ## Upper bounds on compact subintervals -/

section
open LengthGrowth ActualFlow ActualFlow.ForwardImmersion
open Evolution Evolution.Sequence Label Label.Geometry Frenet

variable {P ξ K M R ε c d t s m a b u v x y h k C T A D r z : ℝ} {p : Flow T K M}
open Oscillation Oscillation.Rotor
variable {H : ℝ → ℝ → ℝ} {B : ℝ}
variable {ρ M₀ : ℕ → ℝ} {w : ∀ n,Axis K (ρ n) (M₀ n)}
variable {X₀ X₁ W₀ W₁ S₀ : ℕ → ℝ → ℝ} {f g l v₀ q u₁ : ℝ → ℝ}

open Average
open Function (rightLim)
open Planar
variable {F₀ F₁ F₂ F₃ P₁ P₂ Q₁ Q₂ : ℝ → ℝ}
variable {z₀ : ∀ n,Axis K (ρ n) (M₀ n)}

theorem arc_upper (h : Law X₀ f) (p : ∀ n x,0≤X₀ n x)
    (i : a∈unitSeg) (j : b∈unitSeg) (o : a≤b)
    (u : (∫ x in a..b,f x)<B) :
    ∀ᶠ n in atTop,(∫ x in a..b,X₀ n x)≤B := by
  obtain ⟨k,t⟩ := ((shield_limit h.lim i j o).eventually (gt_mem_nhds u)).exists
  filter_upwards [(h.test (fixed (shield_ct a b k))).eventually (gt_mem_nhds t)] with n l
  apply le_trans _ (le_of_lt l)
  unfold pair
  rw [show (∫ x in a..b,X₀ n x)=(∫ x in a..b,shield a b k x*X₀ n x) from
    intervalIntegral.integral_congr (fun x m => by rw [uIcc_of_le o] at m;rw [shield_eq k m,one_mul])]
  exact intervalIntegral.integral_mono_interval i.1 o j.2
    (Eventually.of_forall fun x => mul_nonneg (shield_nn _ _ _ _) (p n x))
    (((shield_ct a b k).mul (h.ct n)).intervalIntegrable _ _)

theorem slow_cut (h : Slow X₀ f) (d : ℝ) :
    Slow (fun n x => max d (X₀ n x)) (fun x => max d (f x)) := by
  refine ⟨fun n => continuous_const.max (h.ct n),continuous_const.max h.lim,?_⟩
  exact uniform_test (continuous_const.max h.lim).continuousOn (fun _ i _ p u _ k =>
    tendsto_const_nhds.max (h.read i p u k))

theorem remove_weight (h : Law (fun n x => X₀ n x*X₁ n x) f)
    (r : Slow X₁ g) (p : ∀ n x,0≤X₀ n x) (v : ∀ n x,0≤X₁ n x)
    (i : a∈unitSeg) (j : b∈unitSeg) (o : a≤b) (l : ∀ x∈Icc a b,0<g x)
    (u : (∫ x in a..b,f x/g x)<B) :
    ∀ᶠ n in atTop,(∫ x in a..b,X₀ n x)≤B := by
  obtain ⟨y,m,s⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr o) r.lim.continuousOn
  let d := g y/2
  have e : 0<d := half_pos (l y m)
  have t : ∀ n x,0<max d (X₁ n x) := fun _ _ => e.trans_le (le_max_left _ _)
  have q : ∀ x,0<max d (g x) := fun _ => e.trans_le (le_max_left _ _)
  have H := h.mul ((fixed (continuous_const (y:=(1:ℝ)))).div (slow_cut r d)
    (fun n x => (t n x).ne') (fun x => (q x).ne'))
  have k : (∫ x in a..b,(1/max d (g x))*f x)<B := by
    refine lt_of_eq_of_lt (intervalIntegral.integral_congr ?_) u
    intro x k
    rw [uIcc_of_le o] at k
    dsimp only
    rw [max_eq_right (show d≤g x from (half_le_self (l y m).le).trans (s k)),one_div,div_eq_mul_inv,mul_comm]
  filter_upwards [arc_upper H (fun n x => mul_nonneg (div_nonneg zero_le_one (t _ _).le)
    (mul_nonneg (p _ _) (v _ _))) i j o k,
    Metric.tendstoUniformlyOn_iff.mp r.uniform _ e] with n z k₁
  refine le_trans (le_of_eq (intervalIntegral.integral_congr ?_)) z
  intro x h₁
  rw [uIcc_of_le o] at h₁
  have e₁ := k₁ x (Icc_subset_Icc i.1 j.2 h₁)
  rw [Real.dist_eq] at e₁
  have g₁ : d≤X₁ n x := by
    have g₂ : g y≤g x := s h₁
    unfold d at *
    linarith only [g₂,(abs_lt.mp e₁).2]
  dsimp only
  rw [max_eq_right g₁]
  field_simp [(e.trans_le g₁).ne']

end

/-! ## Positive-stress length and normal covariance -/

section
open LengthGrowth ActualFlow ActualFlow.ForwardImmersion
open Evolution Evolution.Sequence Label Label.Geometry Frenet

variable {P ξ K M R ε c d t s m a b u v x y h k C T A D r z : ℝ} {p : Flow T K M}
open Oscillation Oscillation.Rotor
variable {H : ℝ → ℝ → ℝ} {B : ℝ}
variable {ρ M₀ : ℕ → ℝ} {w : ∀ n,Axis K (ρ n) (M₀ n)}
variable {X₀ X₁ W₀ W₁ S₀ : ℕ → ℝ → ℝ} {f g l v₀ q u₁ : ℝ → ℝ}

open Average
open Function (rightLim)
open Planar
variable {F₀ F₁ F₂ F₃ P₁ P₂ Q₁ Q₂ : ℝ → ℝ}
variable {z₀ : ∀ n,Axis K (ρ n) (M₀ n)}

def arclength (m : ℝ) (P₁ P₂ : ℝ → ℝ) (x : ℝ) :=
  (m/mean)*(rad P₁ P₂ x)⁻¹

def tensor (m u v : ℝ) (P₁ P₂ : ℝ → ℝ) (x : ℝ) :=
  quadratic m u v P₁ P₂ x / amplitude P₁ P₂ x^10

theorem amp_pos (i : 0<N (P₁ x) (P₂ x)) : 0<amplitude P₁ P₂ x :=
  Real.sqrt_pos.mpr (Real.sqrt_pos.mpr i)

namespace Joined
variable (h₀ : Joined w z₀ m P₁ P₂)
include h₀

theorem length_bound (i : a∈unitSeg) (j : b∈unitSeg) (o : a≤b)
    (l : ∀ x∈Icc a b,0<N (P₁ x) (P₂ x)) (d : (∫ x in a..b,arclength m P₁ P₂ x)<B) :
    ∀ᶠ n in atTop,(∫ x in a..b,(w n).g x)≤B := by
  apply remove_weight h₀.weight (h₀.mode.root.pow 6)
    (fun n x => ((w n).pg' x).le) (fun n x => pow_nonneg ((w n).root_nn x) _)
    i j o (fun x k => pow_pos (amp_pos (l x k)) _)
  refine lt_of_eq_of_lt (intervalIntegral.integral_congr ?_) d
  intro x k
  rw [uIcc_of_le o] at k
  dsimp only
  have u := amp_pos (l x k)
  have t : amplitude P₁ P₂ x^2=rad P₁ P₂ x := Real.sq_sqrt (Real.sqrt_nonneg _)
  rw [arclength,←t]
  field_simp

theorem tensor_bound (i : a∈unitSeg) (j : b∈unitSeg) (o : a≤b)
    (l : ∀ x∈Icc a b,0<N (P₁ x) (P₂ x)) (d : (∫ x in a..b,tensor m u v P₁ P₂ x)<B) :
    ∀ᶠ n in atTop,(∫ x in a..b,oriented (w n) (z₀ n) u v x)≤B :=
  remove_weight (h₀.covariance u v) (h₀.mode.root.pow 10)
    (fun n x => mul_nonneg ((w n).pg' x).le (sq_nonneg _))
    (fun n x => pow_nonneg ((w n).root_nn x) _)
    i j o (fun x k => pow_pos (amp_pos (l x k)) _) d

theorem tensor_ct (i : 0<N (P₁ x) (P₂ x)) (u v) :
    ContinuousAt (tensor m u v P₁ P₂) x :=
  (h₀.covariance u v).lim.continuousAt.div (h₀.mode.root.lim.pow 10).continuousAt
    (pow_ne_zero _ (amp_pos i).ne')

end Joined

end

end LengthGrowth.LongChords.Recovery.Material.Zero

#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.shield_limit
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.arc_upper
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.remove_weight
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Joined.tensor_bound
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Joined.length_bound
