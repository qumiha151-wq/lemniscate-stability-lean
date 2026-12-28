import LengthGrowth.LongChords.ZeroOscillator

/-! # Weighted averaging across stress zeros -/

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

namespace Axis
variable (w : Axis K ε m)

def potential (a : Modes.Centered H) (x) := ε*w.square x*oval a (w.mark x) (w.rate x)
def mode (H : ℝ → ℝ → ℝ) (x) := w.square x*w.oscillation H x

theorem osc_bound (h : ∀ t,|H (orbit t) (momentum t)|≤B) (x) :
    |w.oscillation H x|≤w.g x*w.root x*B := by
  rcases (w.s_nn x).eq_or_lt with e|e
  · have j : w.root x=0 := by simp [root,←e]
    simp [oscillation,j]
  obtain ⟨φ,_,a⟩ := w.lift x e
  obtain ⟨l,r⟩ := a.self_of_nhds
  rw [oscillation,signal,l,r,abs_mul,abs_of_pos (mul_pos (w.pg' x) (w.root_pos x e))]
  exact mul_le_mul_of_nonneg_left (h _) (mul_nonneg (w.pg' x).le (w.root_nn x))

theorem osc_ct (a : Modes.Centered H) : Continuous (w.oscillation H) := by
  obtain ⟨B,_,_,h⟩ := a.cap
  apply continuous_iff_continuousAt.mpr
  intro x
  rcases (w.s_nn x).eq_or_lt with e|e
  · have j : w.root x=0 := by simp [root,←e]
    have k := ((w.cg.mul w.cr).mul (continuous_const (y:=B))).tendsto x
    simp only [Pi.mul_apply,j,mul_zero,zero_mul] at k
    unfold ContinuousAt
    rw [show w.oscillation H x=0 by simp [oscillation,j]]
    exact squeeze_zero_norm (fun y => by rw [Real.norm_eq_abs];exact w.osc_bound h _) k
  have t := w.root_pos x e
  have l : ContinuousAt w.mark x := w.cu.continuousAt.div w.cr.continuousAt t.ne'
  have m : ContinuousAt w.rate x := w.cp.continuousAt.div
    (w.cr.continuousAt.pow 2) (pow_ne_zero _ t.ne')
  exact (w.cg.mul w.cr).continuousAt.mul (a.ct.continuousAt.comp (l.prodMk_nhds m))

theorem potential_bound (a : Modes.Centered H) (j : 0≤B) (b : ∀ t,|a.Q t|≤B) (x) :
    |w.potential a x|≤ε*(K^2+K^2)*B := by
  rw [potential,abs_mul,abs_of_nonneg (mul_nonneg w.scale.le (w.s_nn x))]
  exact mul_le_mul (mul_le_mul_of_nonneg_left
    (add_le_add (sq_le_sq.mpr ((w.ebd x).trans (le_abs_self _)))
      (sq_le_sq.mpr ((w.boundP x).trans (le_abs_self _)))) w.scale.le)
      (oval_bound a j b _ _) (abs_nonneg _) (by have := w.scale;positivity)

theorem flat (a : Modes.Centered H) (l : w.square x=0) :
    HasDerivAt (w.potential a) 0 x := by
  obtain ⟨B,b,k,_⟩ := a.cap
  have u : w.p x=0 := by
    unfold square stress2 at l
    nlinarith only [l,sq_nonneg (bend w.u x)]
  have t := (w.dS x).const_mul ε
  rw [u,mul_zero,zero_mul,mul_zero] at t
  have y := t.mul_const B
  rw [zero_mul,hasDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff] at y
  rw [hasDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro r p
  filter_upwards [y p] with s h
  simp only [smul_zero,sub_zero,l,mul_zero,zero_mul,Real.norm_eq_abs] at h
  rw [smul_zero,sub_zero,show w.potential a x=0 by simp [potential,l],sub_zero,Real.norm_eq_abs]
  apply le_trans _ h
  rw [potential,abs_mul,abs_mul (ε*w.square s) B,abs_of_nonneg b]
  exact mul_le_mul_of_nonneg_left (oval_bound a b k _ _) (abs_nonneg _)

end Axis

end

/-! ## The correction term is controlled by the force in arclength -/

section
open LengthGrowth ActualFlow ActualFlow.ForwardImmersion
open Evolution Evolution.Sequence Label Label.Geometry Frenet

variable {P ξ K M R ε c d t s m a b u v x y h k C T A D r z : ℝ} {p : Flow T K M}
open Oscillation Oscillation.Rotor
variable {H : ℝ → ℝ → ℝ} {B : ℝ}

namespace Axis
variable (w : Axis K ε m)

def spur (a : Modes.Centered H) (x) := ε*(w.g x*w.f x)*
  (2*w.p x*oval a (w.mark x) (w.rate x)-w.u x*w.root x/2*w.signal H x)
theorem dpulse (a : Modes.Centered H) (x) :
    HasDerivAt (w.potential a) (w.mode H x+w.spur a x) x := by
  rcases (w.s_nn x).eq_or_lt with l|l
  · have h : w.p x=0 := by
      unfold square stress2 at l
      nlinarith only [l,sq_nonneg (bend w.u x)]
    rw [show w.mode H x+w.spur a x=0 by simp [mode,spur,h,root,←l]]
    exact w.flat a l.symm
  obtain ⟨φ,d,e⟩ := w.lift x l
  have b : HasDerivAt (fun y => oval a (w.mark y) (w.rate y))
      (w.signal H x*w.frequency x) x := by
    have h := e.self_of_nhds
    rw [signal,h.1,h.2]
    apply ((a.primitive (φ x)).comp x d).congr_of_eventuallyEq
    filter_upwards [e] with y j
    rw [j.1,j.2,oval_value]
    rfl
  convert! ((w.dS x).const_mul ε).mul b using 1
  unfold mode oscillation spur frequency
  have p := w.scale
  have q := w.root_pos x l
  rw [mark,←w.fourth x]
  field_simp
  ring

def highRoot (K : ℝ) := √(√(K^2+K^2))
def sizeMode (K B : ℝ) := 2*K*B+K*highRoot K/2*B

theorem spur_bound (a : Modes.Centered H)
    (i : 0≤B) (j : ∀ t,|a.Q t|≤B) (b : ∀ t,|H (orbit t) (momentum t)|≤B) (x) :
    |w.spur a x|≤ε*sizeMode K B*(w.g x+w.loss x) := by
  have k := w.nonneg
  have p := w.scale
  have l := w.pg' x
  have r : 0≤highRoot K := Real.sqrt_nonneg _
  have v : |w.u x*w.root x/2*w.signal H x|≤K*highRoot K/2*B := by
    rcases (w.s_nn x).eq_or_lt with e|e
    · have t : w.root x=0 := by simp [root,←e]
      rw [t,mul_zero,zero_div,zero_mul,abs_zero]
      positivity
    obtain ⟨φ,_,h⟩ := w.lift x e
    have y := h.self_of_nhds
    rw [abs_mul,abs_div,abs_mul,abs_of_nonneg (w.root_nn x),abs_of_pos (by norm_num : (0:ℝ)<2),
      signal,y.1,y.2]
    exact mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul (w.boundU x) (w.root_hi x)
      (w.root_nn x) k) (by norm_num)) (b _) (abs_nonneg _) (by positivity)
  rw [spur,abs_mul,abs_mul,abs_mul,abs_of_pos p,abs_of_pos l]
  have y := (abs_sub _ _).trans (add_le_add (show |2*w.p x*oval a (w.mark x) (w.rate x)|≤2*K*B by
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (w.boundP x) (by norm_num))
      (oval_bound a i j _ _) (abs_nonneg _) (by positivity)) v)
  have q : w.g x*|w.f x|≤w.g x+w.loss x := by
    unfold loss
    linarith only [mul_le_mul_of_nonneg_left (show |w.f x|≤1+w.f x^2 by
      nlinarith only [sq_nonneg (|w.f x|-1),sq_abs (w.f x),sq_nonneg (w.f x)]) l.le]
  rw [mul_right_comm ε (sizeMode K B)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left q p.le) y (abs_nonneg _)
    (mul_nonneg p.le (add_nonneg l.le (w.loss_nn x)))
end Axis

end

/-! ## Weak cancellation of the centered modes, including zeros -/

section
open LengthGrowth ActualFlow ActualFlow.ForwardImmersion
open Evolution Evolution.Sequence Label Label.Geometry Frenet

variable {P ξ K M R ε c d t s m a b u v x y h k C T A D r z : ℝ} {p : Flow T K M}
open Oscillation Oscillation.Rotor
variable {H : ℝ → ℝ → ℝ} {B : ℝ}

namespace Axis
variable (w : Axis K ε m)

theorem mode_ct (a : Modes.Centered H) : Continuous (w.mode H) :=
  w.cs.mul (w.osc_ct a)

theorem weighted_cap (a : Modes.Centered H) (i : 0≤B)
    (h : ∀ t,|H (orbit t) (momentum t)|≤B) :
    Average.norm₁ (w.mode H)≤(K^2+K^2)*(highRoot K*B)*K := by
  have l : 0≤highRoot K := Real.sqrt_nonneg _
  have m := total_mon (f:=fun x => |w.mode H x|)
    (g:=fun x => (K^2+K^2)*(highRoot K*B)*w.g x)
    (w.mode_ct a).abs (continuous_const.mul w.cg) (fun x => by
      rw [mode,abs_mul,abs_of_nonneg (w.s_nn x),
        show (K^2+K^2)*(highRoot K*B)*w.g x=(K^2+K^2)*(w.g x*highRoot K*B) by ring]
      have s : w.square x≤K^2+K^2 := add_le_add
        (sq_le_sq.mpr ((w.ebd x).trans (le_abs_self _)))
        (sq_le_sq.mpr ((w.boundP x).trans (le_abs_self _)))
      exact mul_le_mul s ((w.osc_bound h x).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (w.root_hi x) (w.pg' _).le) i)) (abs_nonneg _) (by positivity))
  rw [total_scale] at m
  exact m.trans (mul_le_mul_of_nonneg_left w.length (by positivity))

theorem prim_estimate (a : Modes.Centered H)
    (i : 0≤B) (j : ∀ t,|a.Q t|≤B) (b : ∀ t,|H (orbit t) (momentum t)|≤B)
    (d : w.cost≤D) (e : x∈unitSeg) :
    |prim (w.mode H) x|≤ε*(sizeMode K B*(K+D)+2*(K^2+K^2)*B) := by
  have s (y) : HasDerivAt (fun t => w.potential a t-prim (w.mode H) t) (w.spur a y) y := by
    convert! (w.dpulse a y).sub (prime (w.mode_ct a) y) using 1
    ring
  have p : Continuous w.loss := w.continuous_cost
  have h := by_primitive e.1 (g:=fun y => ε*sizeMode K B*(w.g y+w.loss y))
    (continuous_const.mul (w.cg.add p)) (fun y _ => s y) (fun y _ => w.spur_bound a i j b y)
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add
    (w.cg.intervalIntegrable _ _) (p.intervalIntegrable _ _),
    show prim (w.mode H) 0=0 by simp [prim]] at h
  have u : x∈Icc (0:ℝ) (0+1) := by rwa [zero_add]
  have l : 0≤ε*sizeMode K B := by
    have := w.scale
    have := w.nonneg
    unfold sizeMode highRoot
    positivity
  have f := mul_le_mul_of_nonneg_left
    (add_le_add (w.length_arc u) ((w.loss_arc u).trans d)) l
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp h,f,abs_le.mp (w.potential_bound a i j 0),
    abs_le.mp (w.potential_bound a i j x)]
end Axis
variable {ρ M₀ : ℕ → ℝ} {w : ∀ n,Axis K (ρ n) (M₀ n)}
variable {X₀ X₁ W₀ W₁ S₀ : ℕ → ℝ → ℝ} {f g l v₀ q u₁ : ℝ → ℝ}

theorem mode_weak (w : ∀ n,Axis K (ρ n) (M₀ n)) (a : Modes.Centered H)
    (t : Tendsto ρ atTop (𝓝 0)) (d : ∀ n,(w n).cost≤D) :
    Average.Law (fun n => (w n).mode H) (fun _ => 0) := by
  obtain ⟨B,i,j,h⟩ := a.cap
  have t₀ := t.mul_const (Axis.sizeMode K B*(K+D)+2*(K^2+K^2)*B)
  rw [zero_mul] at t₀
  exact Average.of_prim (fun n => (w n).mode_ct a) (fun n => (w n).weighted_cap a i h)
    t₀ (fun n _ s => (w n).prim_estimate a i j h (d n) s)

end

/-! ## Cancellation with a bounded stress weight -/

section
open LengthGrowth ActualFlow ActualFlow.ForwardImmersion
open Evolution Evolution.Sequence Label Label.Geometry Frenet

variable {P ξ K M R ε c d t s m a b u v x y h k C T A D r z : ℝ} {p : Flow T K M}
open Oscillation Oscillation.Rotor
variable {H : ℝ → ℝ → ℝ} {B : ℝ}
variable {ρ M₀ : ℕ → ℝ} {w : ∀ n,Axis K (ρ n) (M₀ n)}
variable {X₀ X₁ W₀ W₁ S₀ : ℕ → ℝ → ℝ} {f g l v₀ q u₁ : ℝ → ℝ}

open Average

def Axis.weightedDensity (w : Axis K ε m) (x) := w.g x*w.root x^6

theorem Axis.weighted_balance (w : Axis K ε m) (x) :
    mean*w.weightedDensity x+ε^2*w.σ x=m*w.square x-w.mode Modes.first x*w.root x := by
  have e := w.density x
  change w.g x*(w.energy x+ε^2)=m at e
  unfold Axis.weightedDensity Axis.σ Axis.mode Axis.oscillation Axis.signal Modes.first Axis.mark
  rcases (w.s_nn x).eq_or_lt with i|i
  · have t : w.root x=0 := by simp [Axis.root,←i]
    simp [←i,t]
  have p := w.root_pos x i
  rw [←w.fourth x]
  unfold Axis.energy bend at e
  field_simp
  linear_combination 2*e

theorem weak_bound {V : ℕ → ℝ → ℝ} (a : ∀ n,Continuous (V n))
    {d : ℕ → ℝ} (r : Tendsto d atTop (𝓝 0)) (h : ∀ n,norm₁ (V n)≤d n) :
    Law V (fun _ => 0) := by
  obtain ⟨B,k⟩ := r.bddAbove_range
  exact of_prim a (K:=B) (fun n => (h n).trans (k (mem_range_self _))) r
    (fun n _ j => (prim_abs (a n) j).trans (h n))

variable (t₀ : Tendsto ρ atTop (𝓝 0))
include t₀ in
theorem small_square (w : ∀ n,Axis K (ρ n) (M₀ n)) :
    Law (fun n x => ρ n^2*(w n).σ x) (fun _ => 0) := by
  have d := (t₀.pow 2).mul_const ((K^2+K^2)*K)
  rw [zero_pow (by decide : 2≠0),zero_mul] at d
  apply weak_bound (fun n => continuous_const.mul (w n).cσ) d
  intro n
  have i (x) : (w n).square x≤K^2+K^2 := add_le_add
    (sq_le_sq.mpr (((w n).ebd x).trans (le_abs_self _)))
    (sq_le_sq.mpr (((w n).boundP x).trans (le_abs_self _)))
  unfold norm₁
  have y (x) := abs_of_nonneg (mul_nonneg (sq_nonneg (ρ n)) ((w n).σ_nn x))
  change (∫ x in (0:ℝ)..1, |ρ n^2*(w n).σ x|)≤_
  simp_rw [y]
  rw [intervalIntegral.integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have r := total_mon (w n).cσ (g:=fun x => (K^2+K^2)*(w n).g x)
    (continuous_const.mul (w n).cg) (fun x => by
      rw [mul_comm];exact mul_le_mul_of_nonneg_left (i x) ((w n).pg' x).le)
  rw [total_scale] at r
  exact r.trans (mul_le_mul_of_nonneg_left (w n).length (by positivity))

end

/-! ## Weak limit of the stress-weighted arclength -/

section
open LengthGrowth ActualFlow ActualFlow.ForwardImmersion
open Evolution Evolution.Sequence Label Label.Geometry Frenet

variable {P ξ K M R ε c d t s m a b u v x y h k C T A D r z : ℝ} {p : Flow T K M}
open Oscillation Oscillation.Rotor
variable {H : ℝ → ℝ → ℝ} {B : ℝ}
variable {ρ M₀ : ℕ → ℝ} {w : ∀ n,Axis K (ρ n) (M₀ n)}
variable {X₀ X₁ W₀ W₁ S₀ : ℕ → ℝ → ℝ} {f g l v₀ q u₁ : ℝ → ℝ}

open Average

structure ModesLimit (w : ∀ n,Axis K (ρ n) (M₀ n)) (m : ℝ) (l : ℝ → ℝ) : Prop where
  mass : Tendsto M₀ atTop (𝓝 m)
  root : Slow (fun n => (w n).root) l
  high : Tendsto ρ atTop (𝓝 0)
  bound : ∃ D,∀ n,(w n).cost≤D

namespace ModesLimit
variable (a₁ : ModesLimit w m l)
include a₁

theorem zero (a : Modes.Centered H) : Law (fun n => (w n).mode H) (fun _ => 0) := by
  obtain ⟨_,b₀⟩ := a₁.bound
  exact mode_weak w a a₁.high b₀

theorem density :
    Law (fun n x => mean*(w n).weightedDensity x) (fun x => m*l x^4) := by
  have y := ((number a₁.mass).mul (a₁.root.pow 4)).law
  have b := (a₁.zero Modes.axial).mul a₁.root
  apply ((y.sub b).sub (small_square a₁.high w)).congr
  · intro n x
    rw [(w n).fourth]
    linarith only [(w n).weighted_balance x]
  intro x
  ring

theorem centered (a : Modes.Centered H) :
    Law (fun n x => (w n).weightedDensity x*(w n).signal H x) (fun _ => 0) := by
  apply ((a₁.zero a).mul a₁.root).congr
  · intro n x
    unfold Axis.mode Axis.oscillation Axis.weightedDensity
    rw [←(w n).fourth]
    ring
  intro x
  ring
end ModesLimit

end

end LengthGrowth.LongChords.Recovery.Material.Zero

#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Axis.flat
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Axis.osc_ct
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Axis.dpulse
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Axis.spur_bound
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.mode_weak
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Axis.prim_estimate
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Axis.weighted_balance
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.small_square
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.ModesLimit.density
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.ModesLimit.centered
